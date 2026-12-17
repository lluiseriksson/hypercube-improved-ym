# hypercube-improved-ym

Four-layer formal, exact-rational, dual-interval, and nonlinear lattice gauge verification companion repository for:

> **Lluis Eriksson**, *Universal Conservation Laws, Dimensional Thresholds, and Non-Negative Unit-Hypercube $O(a^2)$-Improved Lattice Gauge Actions* (2026).

## Main Results & Verification Scope

1. **Theorem 1 (Universal Temporal-Span-$\le 1$ Conservation Law, Propagator Structure, and Marginal Link-RP Ceiling):** Exact conservation law $a_1 + 2a_2 + a_3 = -\frac{1}{24} w_{\mathrm{norm}}$ for finite temporal-span-$\le 1$ actions of arbitrary loop length and real weights; off-shell $O(a^2)$ no-go and EOM lock-in $a_3 = -\frac{1}{24}$; degree-$\le (d-2)$ dispersion polynomial in $z = \hat{k}_0^2$ (strictly real finite $z$-roots whenever $B_T(\vec{p}) \succ 0$; real positive energies iff $K_T(\vec{p}) \succ 0$); universal 4D 3-basis representation and Gauss-law identities $K_{\mathrm{eff},\perp}(\pi,0,0) = \frac{1}{3}w_{\mathrm{norm}} - 16 a_1$ and $K_{\mathrm{eff},--}(\pi,\pi,0) = -24 a_1$ (whenever $\sigma_{00} \neq 0$).
2. **Theorem 2 (Complete 13-Orbit Classification in General $d \ge 4$ and Length-$\le 8$ Dimensional Thresholds):** Closed-form polynomials for all 13 $O(d,\mathbb{Z})$ unit-hypercube orbits of length $\le 8$ ($892$ loops/site in 4D); non-negative 4D non-Abelian solutions with sharp $\max c_0 = \frac{1}{3}$ (unique Farkas dual $(\frac{1}{3}, -16, -24)$, integer slacks $(0,8,4,4,24,32,0,32,16,0,0,0,0)$), headed by $S_{\mathrm{HC9}} = \frac{1}{3}S_0 + \frac{1}{72}S_9$ and $S_{\mathrm{HC11}} = \frac{1}{3}S_0 + \frac{1}{48}S_{11}$; exact length-$\le 8$ dimensional phase transitions $d_c^{\mathrm{NA}}(8) = 6$ and $d_c^{\mathrm{Ab}}(8) = 9$.
3. **Theorem 3 (Universal $\alpha_2$-Classification and Exact Degree-$(2,2,2)$ Bernstein Proof of Marginal Gaussian Link-RP):** Global marginal Gaussian link-RP holds iff $\alpha_2 \ge \frac{1}{6}$ (degeneracy confined to the three face-diagonals for $\alpha_2 > \frac{1}{6}$, extending to the three Brillouin-zone edges $(p_1,\pi,\pi)$ at $\alpha_2 = \frac{1}{6}$). Sharp dichotomy between $S_{\mathrm{HC9}}$ ($\alpha_2 = \frac{4}{9}$) and $S_{\mathrm{HC11}} \equiv_{\mathrm{free}} S_{\mathrm{HC7}}$ ($\alpha_2 = 0$), with $S_{\mathrm{HC}}(2/5)$ ($\alpha_2 = \frac{8}{45}$) inside $(\frac{3}{8}, 1]$.
4. **Theorem 4 (Exact 12-Edge Joint-Saturated $O(\tilde{\beta}^2)$ Non-Perturbative Link-RP Breakdown):** One-cut gauge-fixed proof that $\langle F_{\tilde{\beta}} \Theta_{1/2} F_{\tilde{\beta}} \rangle_{\tilde{\beta}} = -\frac{\tilde{\beta}^2}{N^2}(\frac{c_9^2}{8} + \frac{c_{11}^2}{4}) + O(\tilde{\beta}^3) < 0$ across the combined family $c_0 S_0 + c_9 S_9 + c_{11} S_{11}$ for all $\mathrm{SU}(N)$ ($N \ge 3$) and $\mathrm{U}(1)$.
5. **Theorem 5 (Unit-Normalized $O(a^4)$ Eigenvalues, Certified Pointwise 4D Dispersion, and Conditional Stability Margin):** Unit-normalized null-wave eigenvalues (out-of-plane cancellation at $\theta = 2/5$ vs $\alpha_2$-independent in-plane branch), Arb 256-bit + `mpmath.iv` 85-digit dispersion enclosures at selected canonical momenta and polarizations, and conditional weak-coupling stability on the $w_{\mathrm{norm}} = 1, a_1 \le 0$ non-negative manifold via Schur-complement superadditivity.

## Four-Layer Verification Quickstart

```bash
# Layer 1: Pure-Init Lean 4.36.0 (27 algebraic/Farkas/Bernstein/arithmetic kernel theorems, 0 sorry, 0 Classical.choice)
cd lean && lake build --wfail && lake env lean AuditAxioms.lean

# Layer 2: Zero-float exact-Q certificate (AST=(0,0,0), byte-for-byte check)
python3 src/verify_exact_q.py --check

# Layer 3: Dual arbitrary-precision interval certificate (Arb 256-bit + mpmath.iv 85-digit)
python3 src/verify_intervals.py --check

# Layer 4: Independent nonlinear SU(2)/SU(3)/SU(4), Brillouin-zone, Haar & concordance tests
pytest -v -W error tests/test_hypercube_ym.py

# Checksum manifest
sha256sum -c MANIFEST.sha256
```

## License

MIT License (see `LICENSE`).
