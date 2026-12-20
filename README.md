# Degree-Uniform Boundedness and Dynamical Lang Bounds for Unicritical Polynomials from Vojta's Conjecture

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.04762v1`](https://hexagonmath.org/abs/2612.04762)  
**Sequel (All Polynomials):** [`hexagon:2612.04932v1`](https://hexagonmath.org/abs/2612.04932) ([`general-poly-morton-silverman`](https://github.com/robertkohahimn/general-poly-morton-silverman))

## Headline Results (Assuming Vojta's Bounded-Degree Truncated Height Conjecture)
1. **Unconditional Discriminant Obstruction:** Proves unconditionally that any $abcd$-inequality over varying number fields of bounded degree must carry a discriminant term at least $(1-\varepsilon)d_K - O(1)$, creating an exact obstruction to fixed-depth cross-ratio arguments at ramified bad places where $\lambda_{\mathrm{crit},v}(f) < \frac{1+\varepsilon}{2}\log p$ (e.g., $z^2 - 1/q$ over $\mathbb{Q}(\sqrt{q})$).
2. **Degree-Uniform Morton–Silverman & Dynamical Lang for Unicritical Polynomials:** Combines descent to the dynamically generated field $K_0 = \mathbb{Q}(c, T)$ (where $d_{K_0} \le \Lambda(d, D) h_{\mathrm{crit}}(f) + O_{d,D}(1)$) with **level-$m$ disk depth amplification**, boosting local cross-ratio gains from $2\lambda_{\mathrm{crit},v}(f)$ to $(m+1)(d-1)\lambda_{\mathrm{crit},v}(f)$ while keeping the truncated radical cost bounded by $\lambda_{\mathrm{crit},v}(f)$. Yields uniform constants $B(d,D) \ge 1$ and $\kappa(d,D) > 0$ depending only on $(d, D)$ such that $\#\operatorname{PrePer}(z^d+c, K) \le B(d,D)$ and $\hat{h}_f(P) \ge \kappa(d,D)\max\{1, h_{\mathrm{crit}}(f)\}$ for all non-preperiodic $P \in K$.
3. **Self-Contained Equidistribution & General-Polynomial Reduction:** Supplies explicit, compactness-free proofs of all unicritical equidistribution, critical-height concentration, and adelic-goodness inputs over $K$-rational subsets, and reduces general degree-$d$ polynomials to Hypothesis `(DP)` (subsequently resolved in `hexagon:2612.04932v1`).

## Repository Layout & Verification
- `main.tex` — Complete single-file `amsart` manuscript (as submitted to Hexagon).
- `anc/` — Exact-arithmetic pure standard-library Python verification suite (**1,206,850 checks, 0 failures**). Run: `python3 anc/ref1_adversarial_checks.py`
