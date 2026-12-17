# hypercube-improved-ym

Four-layer formal, exact-rational, dual-interval, and nonlinear lattice gauge verification companion repository for:

> **Lluis Eriksson**, *Universal Conservation Laws, Exact Dimensional Phase Transitions, and All-Positive Ghost-Free Unit-Hypercube $O(a^2)$-Improved Lattice Gauge Actions in Four Dimensions* (2026).

## Main Results Verified

1. **Theorem 1 (Universal Temporal-Span-$\le 1$ Conservation Law, Ghost-Freedom, and Marginal Link-RP Ceiling):** Exact conservation law $a_1 + 2a_2 + a_3 = -\frac{1}{24} w_{\mathrm{norm}}$ for arbitrary loop length $2k$ and arbitrary real weights $c_{\mathcal{C}} \in \mathbb{R}$, unconditional off-shell $O(a^2)$ no-go, universal EOM lock-in $a_3 = -\frac{1}{24}$, complete absence of tree-level ghost poles, universal 3-basis representation in 4D, and universal Gauss-law cross-slab identities $K_{\mathrm{eff},\perp}(\pi,0,0) = \frac{1}{3}w_{\mathrm{norm}} - 16 a_1$ and $K_{\mathrm{eff},--}(\pi,\pi,0) = -24 a_1$.
2. **Theorem 2 (Complete 13-Orbit Classification in General $d \ge 4$ and Exact Dimensional Phase Transitions):** Closed-form polynomials in $d$ for all 13 $O(d,\mathbb{Z})$ unit-hypercube orbits of length $\le 8$; breaking the 6-link $d_c = 4$ barrier with all-positive weights and sharp maximal plaquette weight $\max c_0 = \frac{1}{3}$ (certified by Farkas dual $(\frac{1}{3}, -16, -24)$), headed by $S_{\mathrm{HC9}} = \frac{1}{3}S_0 + \frac{1}{72}S_9$ and $S_{\mathrm{HC11}} = \frac{1}{3}S_0 + \frac{1}{48}S_{11}$; exact dimensional phase transitions $d_c^{\mathrm{NA}}(8) = 6$ (non-Abelian, via $2a_1(d) + 3a_2(d) < 0$) and $d_c^{\mathrm{Ab}}(8) = 9$ (pure $\mathrm{U}(1)$).
3. **Theorem 3 (Universal $\alpha_2$-Classification and Exact Degree-$(2,2,2)$ Bernstein Proof of Marginal Gaussian Link-RP):** Global marginal Gaussian link-RP holds if and only if $\alpha_2 \ge \frac{1}{6}$, proved with zero subdivision via exact degree-$(2,2,2)$ Bernstein coefficients for both $Q(u_1,u_2,u_3;\alpha_2)$ and $\sigma_{00}\operatorname{Tr}(K_{\mathrm{eff}})$. Sharp dichotomy between $S_{\mathrm{HC9}}$ ($\alpha_2 = \frac{4}{9} > \frac{1}{6}$) and $S_{\mathrm{HC11}} \equiv_{\mathrm{free}} S_{\mathrm{HC7}}$ ($\alpha_2 = 0 < \frac{1}{6}$), and Pythagorean $O(a^4)$-cancelling convex point $S_{\mathrm{HC}}(2/5)$ ($\alpha_2 = \frac{8}{45} > \frac{1}{6}$).
4. **Theorem 4 (Exact 12-Edge Joint-Saturated $O(\tilde{\beta}^2)$ Non-Perturbative Link-RP Breakdown):** Full Gauss-law-preserving one-cut gauge-fixed proof that $\langle F \Theta_{1/2} F \rangle = -\frac{\tilde{\beta}^2 c_9^2}{8 N^2} + O(\tilde{\beta}^3) < 0$ ($S_{\mathrm{HC9}}$) and $-\frac{\tilde{\beta}^2 c_{11}^2}{4 N^2} + O(\tilde{\beta}^3) < 0$ ($S_{\mathrm{HC11}}$) for all $\mathrm{SU}(N)$ ($N \ge 3$) and $\mathrm{U}(1)$, while Osterwalder--Seiler site-RP holds at all $\beta > 0$.
5. **Theorem 5 (Certified Dual-Interval 4D Dispersion and Radiative Stability Margin):** Arb 256-bit + `mpmath.iv` 85-digit enclosures across 7 canonical momenta showing $S_{\mathrm{HC}}(2/5)$ stays within $4.36\%$ of continuum $|\vec{p}|$ all the way to $(\pi,\pi,\pi)$, plus strict interior radiative stability margin.

## Four-Layer Verification Quickstart

```bash
# Layer 1: Pure-Init Lean 4.36.0 (27 theorems, 0 sorry, 0 Classical.choice, 0 native_decide)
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
