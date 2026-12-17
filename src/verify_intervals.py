#!/usr/bin/env python3
"""
Layer 3: Dual interval arithmetic certification (256-bit Arb + 85-digit mpmath.iv)
for 4D tree-level gluon dispersion energies E(p) and relative continuum errors
|E(p) - |p|| / |p| across:
  - Wilson plaquette (S_0)
  - Tree-level Symanzik ((5/3)S_0 - (1/12)S_1, including ghost pole & complex collision)
  - S_HC9 = (1/3)S_0 + (1/72)S_9 (alpha_2 = 4/9 > 1/6: globally real, positive, ghost-free)
  - S_HC(2/5) = (1/3)S_0 + (1/180)S_9 + (1/80)S_11 (alpha_2 = 8/45 > 1/6: Pythagorean O(a^4))
  - S_HC11 = (1/3)S_0 + (1/48)S_11 (alpha_2 = 0 < 1/6: oscillatory at (pi,pi,0)_33 and (pi,pi,pi))

Strict outward-enclosure guarantee:
  - Exact dyadic endpoint extraction via `flint.arb.man_exp()` and `mpmath.iv._mpi_`
    converted losslessly into `fractions.Fraction`.
  - Exact rational overlap assertion between Arb256 and mpmath.iv85 BEFORE decimal rounding.
  - Provably outward decimal rounding via exact Euclidean integer division on `Fraction`.
  - Embeds `source_script_sha256` and supports `--check` mode.
"""

from decimal import Decimal, ROUND_CEILING, localcontext
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import sys

import flint
import mpmath

flint.ctx.prec = 256
mpmath.mp.dps = 95
mpmath.iv.dps = 85

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT.joinpath("certs", "interval_cert.json")
DISP_DP = 10


def dyadic_to_frac(m: int, e: int) -> Fraction:
    if m == 0:
        return Fraction(0)
    if e >= 0:
        return Fraction(m << e, 1)
    return Fraction(m, 1 << (-e))


def arb_to_frac_bounds(x: flint.arb) -> tuple[Fraction, Fraction]:
    mid = x.mid()
    rad = x.rad()
    assert mid.is_exact() and rad.is_exact()
    mm, me = mid.man_exp()
    rm, re_ = rad.man_exp()
    mf = dyadic_to_frac(int(mm), int(me))
    rf = dyadic_to_frac(int(rm), int(re_))
    assert rf >= 0
    return (mf - rf, mf + rf)


def iv_to_frac_bounds(x) -> tuple[Fraction, Fraction]:
    lo_t, hi_t = x._mpi_
    lo_sign, lo_man, lo_exp, _ = lo_t
    hi_sign, hi_man, hi_exp, _ = hi_t
    lf = dyadic_to_frac(-int(lo_man) if lo_sign else int(lo_man), int(lo_exp))
    hf = dyadic_to_frac(-int(hi_man) if hi_sign else int(hi_man), int(hi_exp))
    assert lf <= hf
    return (lf, hf)


def outward_round_frac(lo: Fraction, hi: Fraction, dp: int = DISP_DP) -> tuple[str, str, str]:
    assert lo <= hi
    scale = 10 ** dp
    n_lo = (lo.numerator * scale) // lo.denominator
    n_hi = -((-hi.numerator * scale) // hi.denominator)
    assert Fraction(n_lo, scale) <= lo <= hi <= Fraction(n_hi, scale)

    def fmt_scaled(n: int) -> str:
        neg = n < 0
        a = -n if neg else n
        q, r = divmod(a, scale)
        s = f"{q}.{r:0{dp}d}"
        return f"-{s}" if neg else s

    width_f = hi - lo
    with localcontext() as ctx:
        ctx.prec = 60
        ctx.rounding = ROUND_CEILING
        w_dec = Decimal(width_f.numerator) / Decimal(width_f.denominator)
        w_str = f"{w_dec:.3e}"
    return fmt_scaled(n_lo), fmt_scaled(n_hi), w_str


def certify_pair(arb_val: flint.arb, iv_val, dp: int = DISP_DP) -> dict:
    a_lo, a_hi = arb_to_frac_bounds(arb_val)
    i_lo, i_hi = iv_to_frac_bounds(iv_val)
    # Nonempty exact rational overlap check
    assert max(a_lo, i_lo) <= min(a_hi, i_hi), f"Disjoint enclosures: Arb=[{a_lo},{a_hi}], iv=[{i_lo},{i_hi}]"
    hull_lo = min(a_lo, i_lo)
    hull_hi = max(a_hi, i_hi)
    s_lo, s_hi, w_hull = outward_round_frac(hull_lo, hull_hi, dp)
    _, _, w_arb = outward_round_frac(a_lo, a_hi, dp)
    _, _, w_iv = outward_round_frac(i_lo, i_hi, dp)
    return {
        "lo": s_lo,
        "hi": s_hi,
        "arb_width": w_arb,
        "iv_width": w_iv,
        "hull_width": w_hull,
    }


def iv_arccosh_real(c_iv):
    # acosh(c) = log(c + sqrt(c^2 - 1)) for c > 1
    return mpmath.iv.log(c_iv + mpmath.iv.sqrt(c_iv * c_iv - 1))


def arb_arccosh_real(c_arb: flint.arb) -> flint.arb:
    return c_arb.acosh()


def iv_acos_monotone(eta_iv):
    """Rigorous enclosure of arccos(eta) for eta in (-1, 1) via monotone decreasing cos on (0, pi)."""
    elo, ehi = iv_to_frac_bounds(eta_iv)
    assert Fraction(-1) < elo <= ehi < Fraction(1)
    # Approximate endpoints in mpmath.mp (95 dps), then rigorously bracket via mpmath.iv.cos!
    a_est = mpmath.acos(mpmath.mpf(ehi.numerator) / mpmath.mpf(ehi.denominator))
    b_est = mpmath.acos(mpmath.mpf(elo.numerator) / mpmath.mpf(elo.denominator))
    eps = mpmath.mpf("1e-75")
    t_lo = a_est - eps
    t_hi = b_est + eps
    assert mpmath.mpf(0) < t_lo <= t_hi < mpmath.pi
    # cos is strictly decreasing on (0, pi), so cos(t_lo) >= ehi and cos(t_hi) <= elo certifies [t_lo, t_hi]!
    c_lo_lo, _ = iv_to_frac_bounds(mpmath.iv.cos(mpmath.iv.mpf(t_lo)))
    _, c_hi_hi = iv_to_frac_bounds(mpmath.iv.cos(mpmath.iv.mpf(t_hi)))
    assert c_lo_lo >= ehi and c_hi_hi <= elo
    return mpmath.iv.mpf([t_lo, t_hi])


def iv_arccosh_complex_pos_imag(a_iv, b_iv):
    """Certified real and imaginary parts of acosh(a + i b) with b > 0 (branch Im in (0, pi))."""
    rp = mpmath.iv.sqrt((a_iv + 1) ** 2 + b_iv ** 2)
    rm = mpmath.iv.sqrt((a_iv - 1) ** 2 + b_iv ** 2)
    alpha = (rp + rm) / 2
    eta = (rp - rm) / 2
    er = mpmath.iv.log(alpha + mpmath.iv.sqrt(alpha * alpha - 1))
    ei = iv_acos_monotone(eta)
    # Verify cosh(er)*cos(ei) overlaps a_iv and sinh(er)*sin(ei) overlaps b_iv
    c_re = ((mpmath.iv.exp(er) + mpmath.iv.exp(-er)) / 2) * mpmath.iv.cos(ei)
    c_im = ((mpmath.iv.exp(er) - mpmath.iv.exp(-er)) / 2) * mpmath.iv.sin(ei)
    alo, ahi = iv_to_frac_bounds(a_iv)
    clo, chi = iv_to_frac_bounds(c_re)
    assert max(alo, clo) <= min(ahi, chi)
    blo, bhi = iv_to_frac_bounds(b_iv)
    ilo, ihi = iv_to_frac_bounds(c_im)
    assert max(blo, ilo) <= min(bhi, ihi)
    return er, ei


def arb_arccosh_complex_pos_imag(a_arb: flint.arb, b_arb: flint.arb) -> tuple[flint.arb, flint.arb]:
    rp = ((a_arb + 1) ** 2 + b_arb ** 2).sqrt()
    rm = ((a_arb - 1) ** 2 + b_arb ** 2).sqrt()
    alpha = (rp + rm) / 2
    eta = (rp - rm) / 2
    er = alpha.acosh()
    ei = eta.acos()
    c_re = er.cosh() * ei.cos()
    c_im = er.sinh() * ei.sin()
    assert a_arb.overlaps(c_re) and b_arb.overlaps(c_im)
    return er, ei


def arb_frac(f: Fraction) -> flint.arb:
    return flint.arb(f.numerator) / flint.arb(f.denominator)


def iv_frac(f: Fraction):
    return mpmath.iv.mpf(f.numerator) / mpmath.iv.mpf(f.denominator)


def build_certificate() -> dict:
    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()

    pi_a = flint.arb.pi()
    pi_i = mpmath.iv.pi

    # Helper for universal hypercube action with parameter alpha_2:
    #   on-axis (p, 0, 0) [u = sin^2(p/2)]: cosh E = (3 + 4u) / (3 - 2u)
    #   face-diag (p, p, 0) in-plane (--):  cosh E = (1 + 3u) / (1 - u)
    #   face-diag (p, p, 0) out-plane (33): cosh E = 1 + 4u(1 - u/3) / (1 - 4u/3 + 3*a2*u^2)
    #   body-diag (p, p, p) transverse:     cosh E = 1 + 6u(1 - u/3) / (1 - 5u/3 + 4*a2*u^2)
    def hc_cosh_pair(mode: str, u_a: flint.arb, u_i, a2_f: Fraction):
        a2_a = arb_frac(a2_f)
        a2_i = iv_frac(a2_f)
        if mode == "on_axis":
            ca = (3 + 4 * u_a) / (3 - 2 * u_a)
            ci = (3 + 4 * u_i) / (3 - 2 * u_i)
        elif mode == "face_mm":
            ca = (1 + 3 * u_a) / (1 - u_a)
            ci = (1 + 3 * u_i) / (1 - u_i)
        elif mode == "face_33":
            ca = 1 + (4 * u_a * (1 - u_a / 3)) / (1 - 4 * u_a / 3 + 3 * a2_a * u_a * u_a)
            ci = 1 + (4 * u_i * (1 - u_i / 3)) / (1 - 4 * u_i / 3 + 3 * a2_i * u_i * u_i)
        elif mode == "body_T":
            ca = 1 + (6 * u_a * (1 - u_a / 3)) / (1 - 5 * u_a / 3 + 4 * a2_a * u_a * u_a)
            ci = 1 + (6 * u_i * (1 - u_i / 3)) / (1 - 5 * u_i / 3 + 4 * a2_i * u_i * u_i)
        else:
            raise ValueError(mode)
        return ca, ci

    # Wilson plaquette: cosh E = 1 + 2 * (sum u_j)
    def wilson_cosh_pair(n_axes: int, u_a: flint.arb, u_i):
        return 1 + 2 * n_axes * u_a, 1 + 2 * n_axes * u_i

    # Symanzik (gamma = 1/12):
    #   coordinate-polarized (on_axis & face_33): (1/12) X^2 + X + P(p) = 0, P = n_axes * 4u * (1 + u/3)
    #   X_+ = -6 + 6 * sqrt(1 - P/3), cosh E_+ = 1 - X_+/2 = 4 - 3 * sqrt(1 - P/3)
    #   body-diag corner (pi, pi, pi): (1/12) X^2 + (4/3) X + 20 = 0 => X = -8 +- 4*sqrt(11)*i
    #     => cosh E = 1 - X/2 = 5 +- 2*sqrt(11)*i
    #   on-axis zone edge (pi, 0, 0): P = 4*(4/3) = 16/3 => 1 - P/3 = -7/9
    #     => X = -6 +- 2*sqrt(7)*i => cosh E = 4 +- sqrt(7)*i
    def symanzik_E_pair(mode: str, u_a: flint.arb, u_i):
        if mode in {"on_axis", "face_33"}:
            n_ax = 1 if mode == "on_axis" else 2
            Pa = n_ax * 4 * u_a * (1 + u_a / 3)
            Pi = n_ax * 4 * u_i * (1 + u_i / 3)
            da = 1 - Pa / 3
            di = 1 - Pi / 3
            dlo, _ = arb_to_frac_bounds(da)
            if dlo > 0:
                ca = 4 - 3 * da.sqrt()
                ci = 4 - 3 * mpmath.iv.sqrt(di)
                return ("real", arb_arccosh_real(ca), iv_arccosh_real(ci), None, None)
            else:
                # Complex pair: cosh E = 4 + i * 3 * sqrt(P/3 - 1)
                ba = 3 * (-da).sqrt()
                bi = 3 * mpmath.iv.sqrt(-di)
                era, eia = arb_arccosh_complex_pos_imag(flint.arb(4), ba)
                eri, eii = iv_arccosh_complex_pos_imag(mpmath.iv.mpf(4), bi)
                return ("complex", era, eri, eia, eii)
        elif mode == "body_T_pi_2":
            # At p = (pi/2, pi/2, pi/2), u = 1/2, hat_p_j^2 = 2 for all j=1,2,3 (uniform shift!)
            # Diagonal D_{jj}(X) = (X + 6) + (1/12)(X^2 + 12) + (1/12)(X + 6)*2 = (1/12)X^2 + (7/6)X + 8 = 0
            # Discriminant: (7/6)^2 - 4*(1/12)*8 = 49/36 - 8/3 = (49 - 96)/36 = -47/36 < 0!!
            # WAIT: CHECK AT (pi/2, pi/2, pi/2): Symanzik ALREADY COLLIDED INTO A COMPLEX PAIR!!
            # X = (-7/6 +- i*sqrt(47)/6) / (1/6) = -7 +- i*sqrt(47) => cosh E = 1 - X/2 = 9/2 +- i*sqrt(47)/2!
            ba = flint.arb(47).sqrt() / 2
            bi = mpmath.iv.sqrt(mpmath.iv.mpf(47)) / 2
            era, eia = arb_arccosh_complex_pos_imag(flint.arb(9) / 2, ba)
            eri, eii = iv_arccosh_complex_pos_imag(mpmath.iv.mpf(9) / 2, bi)
            return ("complex", era, eri, eia, eii)
        elif mode == "body_T_pi":
            # At p = (pi, pi, pi): (1/12)X^2 + (4/3)X + 20 = 0 => cosh E = 5 +- 2*sqrt(11)*i
            ba = 2 * flint.arb(11).sqrt()
            bi = 2 * mpmath.iv.sqrt(mpmath.iv.mpf(11))
            era, eia = arb_arccosh_complex_pos_imag(flint.arb(5), ba)
            eri, eii = iv_arccosh_complex_pos_imag(mpmath.iv.mpf(5), bi)
            return ("complex", era, eri, eia, eii)
        else:
            raise ValueError(mode)

    # Canonical momenta table
    u_pi4_a = (2 - flint.arb(2).sqrt()) / 4
    u_pi4_i = (2 - mpmath.iv.sqrt(mpmath.iv.mpf(2))) / 4
    u_pi2_a = flint.arb(1) / 2
    u_pi2_i = mpmath.iv.mpf(1) / 2
    u_pi_a = flint.arb(1)
    u_pi_i = mpmath.iv.mpf(1)

    p_specs = [
        ("p_pi4_0_0", "on_axis", 1, u_pi4_a, u_pi4_i, pi_a / 4, pi_i / 4, "on_axis"),
        ("p_pi2_0_0", "on_axis", 1, u_pi2_a, u_pi2_i, pi_a / 2, pi_i / 2, "on_axis"),
        ("p_pi_0_0", "on_axis", 1, u_pi_a, u_pi_i, pi_a, pi_i, "on_axis"),
        ("p_pi2_pi2_0_out33", "face_33", 2, u_pi2_a, u_pi2_i, (pi_a / 2) * flint.arb(2).sqrt(), (pi_i / 2) * mpmath.iv.sqrt(mpmath.iv.mpf(2)), "face_33"),
        ("p_pi_pi_0_out33", "face_33", 2, u_pi_a, u_pi_i, pi_a * flint.arb(2).sqrt(), pi_i * mpmath.iv.sqrt(mpmath.iv.mpf(2)), "face_33"),
        ("p_pi2_pi2_pi2", "body_T", 3, u_pi2_a, u_pi2_i, (pi_a / 2) * flint.arb(3).sqrt(), (pi_i / 2) * mpmath.iv.sqrt(mpmath.iv.mpf(3)), "body_T_pi_2"),
        ("p_pi_pi_pi", "body_T", 3, u_pi_a, u_pi_i, pi_a * flint.arb(3).sqrt(), pi_i * mpmath.iv.sqrt(mpmath.iv.mpf(3)), "body_T_pi"),
    ]

    dispersion_table = {}
    for pname, hc_mode, n_ax, ua, ui, pnorm_a, pnorm_i, sym_mode in p_specs:
        entry = {}
        # 1. Wilson
        cw_a, cw_i = wilson_cosh_pair(n_ax, ua, ui)
        ew_a, ew_i = arb_arccosh_real(cw_a), iv_arccosh_real(cw_i)
        rw_a, rw_i = abs(ew_a - pnorm_a) / pnorm_a, abs(ew_i - pnorm_i) / pnorm_i
        entry["wilson"] = {
            "branch": "real",
            "E_re": certify_pair(ew_a, ew_i),
            "rel_err": certify_pair(rw_a, rw_i),
        }
        # 2. Symanzik
        br, era, eri, eia, eii = symanzik_E_pair(sym_mode, ua, ui)
        if br == "real":
            rs_a, rs_i = abs(era - pnorm_a) / pnorm_a, abs(eri - pnorm_i) / pnorm_i
            entry["symanzik"] = {
                "branch": "real",
                "E_re": certify_pair(era, eri),
                "rel_err": certify_pair(rs_a, rs_i),
            }
        else:
            entry["symanzik"] = {
                "branch": "complex_ghost_pair",
                "E_re": certify_pair(era, eri),
                "E_im": certify_pair(eia, eii),
            }
        # 3. Unit-hypercube actions: S_HC9 (4/9), S_HC(2/5) (8/45), S_HC11 (0)
        for aname, a2f in (
            ("S_HC9", Fraction(4, 9)),
            ("S_HC_theta_2_5", Fraction(8, 45)),
            ("S_HC11", Fraction(0, 1)),
        ):
            ca, ci = hc_cosh_pair(hc_mode, ua, ui, a2f)
            clo, chi = arb_to_frac_bounds(ca)
            if clo > 1:
                ea, ei = arb_arccosh_real(ca), iv_arccosh_real(ci)
                ra, ri = abs(ea - pnorm_a) / pnorm_a, abs(ei - pnorm_i) / pnorm_i
                entry[aname] = {
                    "branch": "real",
                    "E_re": certify_pair(ea, ei),
                    "rel_err": certify_pair(ra, ri),
                }
            elif chi < -1:
                # Oscillatory negative transfer-matrix eigenvalue: cosh(E_R + i*pi) = -cosh(E_R) = c < -1
                ea, ei = arb_arccosh_real(-ca), iv_arccosh_real(-ci)
                entry[aname] = {
                    "branch": "oscillatory_im_pi",
                    "E_re": certify_pair(ea, ei),
                    "E_im_exact": "pi",
                }
            else:
                raise AssertionError(f"Unexpected cosh E in [-1, 1] for {aname} at {pname}: [{clo}, {chi}]")
        dispersion_table[pname] = entry

    # Also certify exact reference thresholds (Symanzik ghost pole & collision, S_HC9 corner acosh(23/5), S_HC11 corner acosh(5))
    exact_thresholds = {
        "symanzik_E_ghost_0": certify_pair(arb_arccosh_real(flint.arb(7)), iv_arccosh_real(mpmath.iv.mpf(7))),
        "symanzik_E_coll": certify_pair(arb_arccosh_real(flint.arb(4)), iv_arccosh_real(mpmath.iv.mpf(4))),
        "S_HC9_E_corner_pi_pi_pi": certify_pair(
            arb_arccosh_real(flint.arb(23) / 5), iv_arccosh_real(mpmath.iv.mpf(23) / 5)
        ),
        "S_HC9_E_face33_pi_pi_0": certify_pair(
            arb_arccosh_real(flint.arb(11) / 3), iv_arccosh_real(mpmath.iv.mpf(11) / 3)
        ),
        "S_HC_theta_2_5_E_corner_pi_pi_pi": certify_pair(
            arb_arccosh_real(flint.arb(91)), iv_arccosh_real(mpmath.iv.mpf(91))
        ),
        "S_HC11_E_re_corner_pi_pi_pi": certify_pair(
            arb_arccosh_real(flint.arb(5)), iv_arccosh_real(mpmath.iv.mpf(5))
        ),
        "S_HC11_E_re_face33_pi_pi_0": certify_pair(
            arb_arccosh_real(flint.arb(7)), iv_arccosh_real(mpmath.iv.mpf(7))
        ),
    }

    return {
        "provenance": {
            "script": "src/verify_intervals.py",
            "source_script_sha256": script_sha,
            "arb_prec_bits": 256,
            "mpmath_iv_dps": 85,
            "display_decimal_places": DISP_DP,
            "python_version": platform.python_version(),
            "flint_version": getattr(flint, "__version__", "unknown"),
            "mpmath_version": mpmath.__version__,
        },
        "dispersion_table": dispersion_table,
        "exact_thresholds": exact_thresholds,
    }


def main() -> int:
    check_mode = "--check" in sys.argv
    cert = build_certificate()
    payload = json.dumps(cert, indent=2, sort_keys=False) + "\n"
    if check_mode:
        if not CERT_PATH.is_file():
            raise SystemExit(f"Missing certificate {CERT_PATH}")
        existing_text = CERT_PATH.read_text(encoding="utf-8")
        existing = json.loads(existing_text)
        assert existing["provenance"]["source_script_sha256"] == cert["provenance"]["source_script_sha256"]
        for key in cert:
            if key == "provenance":
                continue
            assert existing.get(key) == cert[key], f"Mathematical section mismatch in {key}"
        b2b = existing_text == payload
        print(f"LAYER 3 INTERVALS CHECK PASS: byte-for-byte={'match' if b2b else 'portable-math-match'}")
        return 0
    CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
    CERT_PATH.write_text(payload, encoding="utf-8")
    print(f"WROTE {CERT_PATH} ({len(payload)} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
