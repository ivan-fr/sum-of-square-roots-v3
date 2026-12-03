# Breaking the Linear-Ansatz Barrier for the Sum-of-Square-Roots Problem (v3)

**Author:** Ivan Besevic (ESIEE-IT, France; `ivan.besevic@edu.esiee-it.fr`; ORCID `0009-0004-4124-1465`)

This repository contains the Version 3 manuscript, expanded Lean 4.36.0 formalization (**5,200 library lines, 37 audited declarations**), independent pure-Rust certification suite (`pandroots 0.31.0`, `pandrealpcs 0.31.0`, `pandsysroots 0.34.0`), and exact symbolic verification scripts.

## What's New in Version 3

1. **Zero-Mazur $p$-Adic Elliptic Curve Engine in Pure Lean 4 (`EllipticCurve.lean`, 1,321 lines):**
   - Formalizes the elementary $p$-adic formal-group torsion-free theorem (`formal_group_torsion_free`) for every odd prime $p \ge 3$ on arbitrary integral short Weierstrass curves using Mathlib's `WeierstrassCurve.Affine.Point`.
   - Completely eliminates Mazur's Torsion Theorem from the base curve $E_1^{(3)}$ at $u = -4$ via the exact doubling $2 P_0 = (-2187000 / 137^2,\, 1609935040 / 137^3) \in E_1(\mathbb{Q}_{137})$ (`e1_k3_infinite_order`).
   - Formalizes the universal 3-torsion derivative $\psi_3(0) = 0$, $\psi_3'(0) = 196608\, a\, \delta_Q^{10}\, n_1\, c_0^5$ (`universal_psi3_derivative`) and elementary Kronecker density on $\mathbb{R}/\mathbb{Z}$ (`kronecker_dense_mod_one`).
2. **Lean-4-Verified $k = 5$ Global Upper Bound (`K5UpperBound.lean`, 1,289 lines):**
   - Proves $r(n, 5) = O(n^{-19/2})$ (`k5_upper_bound`) purely in Lean 4.36.0 using our new compact 1,113-bit family at $u = 100/19$ (signature `(+5, -3)`), via Prony–Lagrange equivalence (`k5_prony_to_moments`), abstract Lemma 2.1 reduction (`k5_moments_to_upper_bound`), and degree-10 polynomial squaring (`sqrt_one_add_approx10`, `k5_pair_approx`).
3. **Conic Jump ($k \to k + 2$) & Explicit Exact Rational $k = 6$ Family ($O(n^{-23/2})$):**
   - Discovers the exact quadratic conic collapse $Y^2 + 3 X^2 = 12(3ac - 2b^2)$ jumping directly from $k$ to $k + 2$: yields a **24-bit $k = 4$ family at $u = -4/11$** (beating v2's 32-bit family) and our compact 1,113-bit $k = 5$ family at $u = 100/19$.
   - Constructs an **explicit exact rational $k = 6$ family** at $u = 100/19$ (10 distinct rational nodes $\le 60{,}502$ bits, signature `(+6, -4)`, moments `0..11` identically zero, moment `12` residual $\approx 30.77 \neq 0$), proving $r(n, 6) = O(n^{-23/2})$ directly in exact rational arithmetic (`scripts/verify_k6_family.py`).
4. **Lean-4-Verified 7-Moment $k = 3$ Surface (`SevenMomentSurface.lean`, 264 lines) & New 2-Pair + 2-Pure Real Curve:**
   - Formalizes the exact affine collapse, Hankel determinants $\det H_3(v)$ and $\det H_4(v)$, $p$-adic denominator constraint $42 \mid D$, magic-line factorization, and degree-5 cubic discriminant $\Delta(e_1)$ in pure Lean 4.
   - Discovers and certifies a brand-new **2-conjugate-pair + 2-pure-term 7-moment $k = 3$ real $(+3, -3)$ curve** at $A_2 = 1/4$ ($F(x) = \Theta(x^{14})$ over $\mathbb{R}$, 60-digit residual $1.46 \times 10^{-58}$).
5. **Independent Pure-Rust Certifier (`rust-certifier/`):**
   - Built on published crates.io verification engines (`pandroots 0.31.0`, `pandrealpcs 0.31.0`, `pandsysroots 0.34.0`, `num-rational 0.4`).
   - Certifies: all 4 simple real branch points of $E_1^{(3)}$ (proving $P_0 = (0, \pm 4)$ lies on the unbounded real component), squarefreeness/genus-2 of $\Delta(e_1)$, real $(+3, -1)$ witness at $v = 6/25$, Krawczyk contraction (`radius = 1.874e-9`) of the 7D 2-pair + 2-pure real $(+3, -3)$ root, exact `BigRational` $p = 137$ doubling on $E_1^{(3)}$, and exact `BigRational` 24-bit conic-jump $k = 4$ at $u = -4/11$.

## Verification Tiers

- **Tier 1 (Machine-Checked Lean 4.36.0 + Pure-Rust Certified + Exact Rational):**
  - Lean 4.36.0 (`SumOfSquareRoots`, 5,200 lines + 39-line `check_axioms.lean`): $k = 2, 3, 4, 5$ global theorems, universal algebraic lemmas, zero-Mazur $p$-adic formal-group engine on $E_1^{(3)}$, universal $\psi_3'(0)$, Kronecker density on $\mathbb{R}/\mathbb{Z}$, and the 7-moment $k = 3$ Diophantine surface. All 37 audited declarations use strictly `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, and zero `native_decide`.
  - Pure Rust (`rust-certifier/`): certified univariate complex root discs, cryptographic `pandrealpcs` commitments, 7D Krawczyk contraction certification, and exact `BigRational` checks.
  - Exact Python rational arithmetic (`scripts/verify_k6_family.py`): explicit $k = 6$ family proving $r(n, 6) = O(n^{-23/2})$.
- **Tier 2 (Proved on Paper):**
  - All-$k$ constructive bound $r(n, k) = O(n^{-2k + 1/2})$ for every $k \ge 2$ (Sections 2–4 of the manuscript). Convergence of real elliptic logarithms, Mazur's Torsion Theorem for general $k \ge 4$ elliptic fibrations, and the inductive real dipole perturbation are proved on paper and are not formalized in Lean.

## Repository Layout

- `paper/sum_of_square_roots_v3.tex` & `paper/sum_of_square_roots_v3.pdf`: Complete AMS manuscript (pure 7-bit ASCII LaTeX).
- `lean/`: Lean 4.36.0 + Mathlib formalization (`SumOfSquareRoots` — 9 modules, 5,200 lines + `check_axioms.lean`):
  - `SumOfSquareRoots/Basic.lean` (284 lines): `diff2`–`diff5`, `T6`, `T8`, `T10`, `sqrt_one_add_approx*`.
  - `SumOfSquareRoots/K2Bounds.lean` (722 lines): sharp $k = 2$ lower and upper bounds.
  - `SumOfSquareRoots/K3UpperBound.lean` (408 lines): explicit $k = 3$ global upper bound.
  - `SumOfSquareRoots/K4UpperBound.lean` (654 lines): compact explicit $k = 4$ global upper bound.
  - `SumOfSquareRoots/K5UpperBound.lean` (1,289 lines): compact explicit $k = 5$ global upper bound ($u = 100/19$).
  - `SumOfSquareRoots/UniversalLemmas.lean` (250 lines): Lean 4 formalization of the Qian–Wang (ISORA 2006, Thm. 4) Vandermonde wall for linear radicands, leading-coeff identity, automatic rational square, universal $U_1(\xi)$, unconditional non-torsion of $z = (23 + 7i\sqrt{3})/26$.
  - `SumOfSquareRoots/EllipticCurve.lean` (1,321 lines): $p$-adic formal-group torsion-free theorem, zero-Mazur `e1_k3_infinite_order` at $p = 137$, universal $\psi_3'(0)$, Kronecker density on $\mathbb{R}/\mathbb{Z}$.
  - `SumOfSquareRoots/SevenMomentSurface.lean` (264 lines): affine collapse, Hankel determinants, $42 \mid D$, magic-line factorization & degree-5 discriminant.
  - `check_axioms.lean` (39 lines): Axiom audit of all 37 declarations.
- `rust-certifier/`: Standalone pure-Rust certification suite (`pandroots 0.31.0`, `pandrealpcs 0.31.0`, `pandsysroots 0.34.0`, `num-rational 0.4`).
- `scripts/`:
  - `verify_general_k.py`: Universal symbolic lemmas, zero-Mazur $p = 137$ doubling, and 250-digit real-geometry dipole chain ($k = 2 \dots 8$).
  - `verify_k4_family.py`: Compact $u = 5$, $k = 4$ family (matching `K4UpperBound.lean`).
  - `verify_k5_family.py`: Compact $u = 100/19$, $k = 5$ family (matching `K5UpperBound.lean`).
  - `verify_k6_family.py`: Conic-jump 24-bit $k = 4$ ($u = -4/11$) and explicit exact rational $k = 6$ ($u = 100/19$, $\le 60{,}502$ bits).
  - `verify_seven_moment_barrier.py`: 7-moment $k = 3$ symbolic checks + 60-digit 2-pair + 2-pure $(+3, -3)$ curve point at $A_2 = 1/4$.

## Reproduction

```bash
# 1. Verify Lean 4.36.0 formalization and 37-theorem axiom audit
cd lean && lake build SumOfSquareRoots && lake env lean check_axioms.lean

# 2. Run independent pure-Rust certifier (pandroots, pandrealpcs, pandsysroots)
cd rust-certifier && cargo test --release && cargo run --release

# 3. Run all five exact symbolic & numerical verification scripts (requires sympy, mpmath)
python3 scripts/verify_general_k.py
python3 scripts/verify_k4_family.py
python3 scripts/verify_k5_family.py
python3 scripts/verify_k6_family.py
python3 scripts/verify_seven_moment_barrier.py

# 4. Compile manuscript
cd paper && tectonic sum_of_square_roots_v3.tex
```
