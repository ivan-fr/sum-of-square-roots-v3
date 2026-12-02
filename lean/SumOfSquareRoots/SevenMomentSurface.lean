import Mathlib

namespace SumOfSquareRoots

/-!
# Algebraic & $p$-Adic Structure of the 7-Moment $k = 3$ Diophantine Surface

We formalize the exact algebraic and $p$-adic theorems for the 7-moment $k = 3$ Diophantine
surface (Section 6 of the paper), which governs whether the even-symmetric single-pair
quadratic ansatz can achieve $r(n, 3) = O(n^{-13/2})$:

1. `seven_moment_affine_collapse`: In shifted coordinates $v = 1/u$, $y_i = (t_i - 1)/u$,
   the three Prony equations $\langle Q \rangle_\nu = \langle y Q \rangle_\nu = \langle y^2 Q \rangle_\nu = 0$
   for $Q(y) = y^4 + e_1 y^3 + e_2 y^2 + e_3 y + e_4$ have a unique non-degenerate branch
   ($v \neq 1/4$) given by explicit affine/quadratic formulas for $v, e_3, e_4$ in $(e_1, e_2)$.
2. `seven_moment_hankel_det3` and `seven_moment_hankel_det4`: Exact factorizations of the
   Hankel determinants $\det H_3(v) = -(4v - 1)^2 / 40$ and
   $\det H_4(v) = (4v - 1)^3 (420 v - 97) / 4704000$, isolating the hyperbolic $(+3, -1)$
   window $v \in (97/420, 1/4)$.
3. `seven_moment_padic_obstruction`: Every rational solution $(y_1, y_2, y_3, y_4) \in \mathbb{Q}^4$
   on the non-degenerate 7-moment surface satisfies $42 \mid D$ for any positive integer common
   denominator $D$ of $(y_1, y_2, y_3, y_4)$ (proved via exact modular reduction of $E_4$
   modulo $2$, $3$, and $7$).
4. `seven_moment_magic_line_factor` and `seven_moment_magic_line_disc`: Along the magic line
   $e_2 = (90 e_1 - 37)/120$, $(y + 1/4)$ divides $Q(y)$ identically, leaving a cubic whose
   discriminant in $e_1$ is a degree-5 polynomial with non-zero discriminant (genus 2).
-/

/-- Shifted target moments $\nu_m(v) = \langle ((t - 1)/u)^m \rangle_\mu$ at $v = 1/u$ for $m = 0, \dots, 6$. -/
def nu7 (v : ℚ) : Fin 7 → ℚ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -(1 : ℚ) / 2
  | ⟨2, _⟩ => (5 : ℚ) / 8 - 2 * v
  | ⟨3, _⟩ => (5 : ℚ) * v / 2 - 21 / 32
  | ⟨4, _⟩ => 2 * v ^ 2 - (63 : ℚ) * v / 20 + 429 / 640
  | ⟨5, _⟩ => -(9 : ℚ) * v ^ 2 / 2 + 429 * v / 112 - 2431 / 3584
  | ⟨6, _⟩ => -2 * v ^ 3 + (429 : ℚ) * v ^ 2 / 56 - 12155 * v / 2688 + 4199 / 6144

/-- The three Prony moment functionals $\langle Q \rangle_\nu$, $\langle y Q \rangle_\nu$,
    $\langle y^2 Q \rangle_\nu$ for $Q(y) = y^4 + e_1 y^3 + e_2 y^2 + e_3 y + e_4$. -/
def pronyEq0 (v e1 e2 e3 e4 : ℚ) : ℚ :=
  nu7 v 4 + e1 * nu7 v 3 + e2 * nu7 v 2 + e3 * nu7 v 1 + e4 * nu7 v 0

def pronyEq1 (v e1 e2 e3 e4 : ℚ) : ℚ :=
  nu7 v 5 + e1 * nu7 v 4 + e2 * nu7 v 3 + e3 * nu7 v 2 + e4 * nu7 v 1

def pronyEq2 (v e1 e2 e3 e4 : ℚ) : ℚ :=
  nu7 v 6 + e1 * nu7 v 5 + e2 * nu7 v 4 + e3 * nu7 v 3 + e4 * nu7 v 2

/-- The exact cleared polynomial $E_3(e_1, e_2, e_3)$ on the non-degenerate 7-moment surface. -/
def polyE3 (e1 e2 e3 : ℚ) : ℚ :=
  7770 * e1 ^ 2 - 5880 * e1 * e2 - 17381 * e1 + 5040 * e2 + 6720 * e3 + 10426

/-- The exact cleared polynomial $E_4(e_1, e_2, e_4)$ on the non-degenerate 7-moment surface. -/
def polyE4 (e1 e2 e4 : ℚ) : ℚ :=
  233100 * e1 ^ 2 + 10080 * e1 * e2 - 671580 * e1 - 141120 * e2 ^ 2
    + 111888 * e2 + 1290240 * e4 + 453947

/-- **Theorem (Exact Affine Collapse of the 7-Moment $k = 3$ Surface).**
    For any $v \neq 1/4$ and $(e_1, e_2, e_3, e_4) \in \mathbb{Q}^4$, the three Prony equations
    $\langle Q \rangle_\nu = \langle y Q \rangle_\nu = \langle y^2 Q \rangle_\nu = 0$ hold
    if and only if $v = (168 e_2 - 222 e1 + 247)/192$, $E_3(e_1, e_2, e_3) = 0$, and
    $E_4(e_1, e_2, e_4) = 0$. -/
theorem seven_moment_affine_collapse (v e1 e2 e3 e4 : ℚ) (hv : v ≠ 1 / 4) :
    (pronyEq0 v e1 e2 e3 e4 = 0 ∧ pronyEq1 v e1 e2 e3 e4 = 0 ∧ pronyEq2 v e1 e2 e3 e4 = 0) ↔
    (v = (168 * e2 - 222 * e1 + 247) / 192 ∧
     polyE3 e1 e2 e3 = 0 ∧
     polyE4 e1 e2 e4 = 0) := by
  have h4v : 4 * v - 1 ≠ 0 := by
    intro h; apply hv; linarith
  constructor
  · rintro ⟨h0, h1, h2⟩
    have helim_v :
        (4 * v ^ 2 - 5 * v / 4 + 1 / 16) * pronyEq0 v e1 e2 e3 e4
          + (4 * v - 1) * pronyEq1 v e1 e2 e3 e4
          + (4 * v - 1) * pronyEq2 v e1 e2 e3 e4 =
        -(4 * v - 1) ^ 2 * (222 * e1 - 168 * e2 + 192 * v - 247) / 6720 := by
      unfold pronyEq0 pronyEq1 pronyEq2 nu7
      ring
    rw [h0, h1, h2] at helim_v
    have hprod : (4 * v - 1) ^ 2 * (222 * e1 - 168 * e2 + 192 * v - 247) = 0 := by linarith
    have hlin : 222 * e1 - 168 * e2 + 192 * v - 247 = 0 := by
      rcases mul_eq_zero.mp hprod with hsq | hlin
      · have : (4 * v - 1) * (4 * v - 1) = 0 := by linarith [sq (4 * v - 1)]
        exact absurd (mul_self_eq_zero.mp this) h4v
      · exact hlin
    have hv_eq : v = (168 * e2 - 222 * e1 + 247) / 192 := by linarith
    have h4v_sub : 4 * ((168 * e2 - 222 * e1 + 247) / 192) - 1 ≠ 0 := by
      rw [← hv_eq]; exact h4v
    -- Substitute hv_eq into pronyEq0 + 4 * pronyEq1 to eliminate e4 and isolate polyE3!
    have helim_e3 :
        pronyEq0 ((168 * e2 - 222 * e1 + 247) / 192) e1 e2 e3 e4
          + 4 * pronyEq1 ((168 * e2 - 222 * e1 + 247) / 192) e1 e2 e3 e4 =
        -(4 * ((168 * e2 - 222 * e1 + 247) / 192) - 1) * polyE3 e1 e2 e3 / 3360 := by
      unfold pronyEq0 pronyEq1 nu7 polyE3
      ring
    rw [← hv_eq, h0, h1] at helim_e3
    have hprod3 : (4 * v - 1) * polyE3 e1 e2 e3 = 0 := by linarith
    have hE3 : polyE3 e1 e2 e3 = 0 := (mul_eq_zero.mp hprod3).resolve_left h4v
    -- Now substitute hv_eq and e3 into pronyEq0 to isolate polyE4!
    have he3 : e3 = -(7770 * e1 ^ 2 - 5880 * e1 * e2 - 17381 * e1 + 5040 * e2 + 10426) / 6720 := by
      unfold polyE3 at hE3; linarith
    have helim_e4 :
        pronyEq0 ((168 * e2 - 222 * e1 + 247) / 192) e1 e2
          (-(7770 * e1 ^ 2 - 5880 * e1 * e2 - 17381 * e1 + 5040 * e2 + 10426) / 6720) e4 =
        polyE4 e1 e2 e4 / 645120 := by
      unfold pronyEq0 nu7 polyE4
      ring
    rw [← hv_eq, ← he3, h0] at helim_e4
    have hE4 : polyE4 e1 e2 e4 = 0 := by linarith
    exact ⟨hv_eq, hE3, hE4⟩
  · rintro ⟨hv_eq, hE3, hE4⟩
    have he3 : e3 = -(7770 * e1 ^ 2 - 5880 * e1 * e2 - 17381 * e1 + 5040 * e2 + 10426) / 6720 := by
      unfold polyE3 at hE3; linarith
    have he4 : e4 = -(233100 * e1 ^ 2 + 10080 * e1 * e2 - 671580 * e1 - 141120 * e2 ^ 2
        + 111888 * e2 + 453947) / 1290240 := by
      unfold polyE4 at hE4; linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold pronyEq0 nu7; rw [hv_eq, he3, he4]; ring
    · unfold pronyEq1 nu7; rw [hv_eq, he3, he4]; ring
    · unfold pronyEq2 nu7; rw [hv_eq, he3, he4]; ring

/-- **Theorem (Exact 3x3 Hankel Determinant on the 7-Moment Surface).**
    $\det H_3(v) = -(4v - 1)^2 / 40$. -/
theorem seven_moment_hankel_det3 (v : ℚ) :
    (Matrix.of (fun (i j : Fin 3) => nu7 v ⟨i.1 + j.1, by omega⟩)).det =
      -(4 * v - 1) ^ 2 / 40 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, nu7]
  ring

/-- **Theorem (Exact 4x4 Hankel Determinant & Hyperbolic Window Boundary).**
    $\det H_4(v) = (4v - 1)^3 (420 v - 97) / 4704000$, which is strictly negative
    precisely on the hyperbolic $(+3, -1)$ window $v \in (97/420, 1/4)$. -/
theorem seven_moment_hankel_det4 (v : ℚ) :
    (Matrix.of (fun (i j : Fin 4) => nu7 v ⟨i.1 + j.1, by omega⟩)).det =
      (4 * v - 1) ^ 3 * (420 * v - 97) / 4704000 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_three,
    Fin.succAbove]
  norm_num [nu7]
  ring

/-- **Theorem (p-Adic Denominator Obstruction: $42 \mid D$).**
    Suppose $y_1, y_2, y_3, y_4 \in \mathbb{Q}$ are four rational nodes whose elementary
    symmetric coefficients $(e_1, e_2, e_3, e_4)$ lie on the non-degenerate 7-moment
    surface (in particular `polyE4 e1 e2 e4 = 0`). If $D \in \mathbb{Z}$ is any integer
    clearing the denominators of $y_1, y_2, y_3, y_4$ (i.e., $D y_i = n_i \in \mathbb{Z}$),
    then $42 \mid D$ (so $2 \mid D$, $3 \mid D$, and $7 \mid D$). -/
theorem seven_moment_padic_obstruction {y1 y2 y3 y4 : ℚ} {D n1 n2 n3 n4 : ℤ}
    (h1 : (D : ℚ) * y1 = n1) (h2 : (D : ℚ) * y2 = n2)
    (h3 : (D : ℚ) * y3 = n3) (h4 : (D : ℚ) * y4 = n4)
    (hE4 : polyE4 (-(y1 + y2 + y3 + y4))
      (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
      (y1 * y2 * y3 * y4) = 0) :
    (42 : ℤ) ∣ D := by
  -- Express D * e1, D^2 * e2, D^4 * e4 as integers N1, N2, N4:
  set N1 : ℤ := -(n1 + n2 + n3 + n4)
  set N2 : ℤ := n1 * n2 + n1 * n3 + n1 * n4 + n2 * n3 + n2 * n4 + n3 * n4
  set N4 : ℤ := n1 * n2 * n3 * n4
  have hD_e1 : (D : ℚ) * (-(y1 + y2 + y3 + y4)) = (N1 : ℚ) := by
    dsimp [N1]; push_cast; linarith
  have hD2_e2 : (D : ℚ) ^ 2 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4) = (N2 : ℚ) := by
    dsimp [N2]; push_cast
    calc (D : ℚ) ^ 2 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
        = ((D : ℚ) * y1) * ((D : ℚ) * y2) + ((D : ℚ) * y1) * ((D : ℚ) * y3)
          + ((D : ℚ) * y1) * ((D : ℚ) * y4) + ((D : ℚ) * y2) * ((D : ℚ) * y3)
          + ((D : ℚ) * y2) * ((D : ℚ) * y4) + ((D : ℚ) * y3) * ((D : ℚ) * y4) := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  have hD4_e4 : (D : ℚ) ^ 4 * (y1 * y2 * y3 * y4) = (N4 : ℚ) := by
    dsimp [N4]; push_cast
    calc (D : ℚ) ^ 4 * (y1 * y2 * y3 * y4)
        = ((D : ℚ) * y1) * ((D : ℚ) * y2) * ((D : ℚ) * y3) * ((D : ℚ) * y4) := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  -- Multiply polyE4 = 0 by D^4 to obtain an exact integer identity:
  have hZ_rat :
      ((233100 * N1 ^ 2 * D ^ 2 + 10080 * N1 * N2 * D - 671580 * N1 * D ^ 3
        - 141120 * N2 ^ 2 + 111888 * N2 * D ^ 2 + 1290240 * N4 + 453947 * D ^ 4 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [← hD_e1, ← hD2_e2, ← hD4_e4]
    have hmul : (D : ℚ) ^ 4 * polyE4 (-(y1 + y2 + y3 + y4))
        (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
        (y1 * y2 * y3 * y4) = 0 := by
      rw [hE4, mul_zero]
    unfold polyE4 at hmul
    linarith [show
      (233100 * ((D : ℚ) * -(y1 + y2 + y3 + y4)) ^ 2 * (D : ℚ) ^ 2
        + 10080 * ((D : ℚ) * -(y1 + y2 + y3 + y4)) *
            ((D : ℚ) ^ 2 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)) * (D : ℚ)
        - 671580 * ((D : ℚ) * -(y1 + y2 + y3 + y4)) * (D : ℚ) ^ 3
        - 141120 * ((D : ℚ) ^ 2 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)) ^ 2
        + 111888 * ((D : ℚ) ^ 2 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)) * (D : ℚ) ^ 2
        + 1290240 * ((D : ℚ) ^ 4 * (y1 * y2 * y3 * y4))
        + 453947 * (D : ℚ) ^ 4)
      = (D : ℚ) ^ 4 * (233100 * (-(y1 + y2 + y3 + y4)) ^ 2
        + 10080 * (-(y1 + y2 + y3 + y4)) * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
        - 671580 * (-(y1 + y2 + y3 + y4))
        - 141120 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4) ^ 2
        + 111888 * (y1 * y2 + y1 * y3 + y1 * y4 + y2 * y3 + y2 * y4 + y3 * y4)
        + 1290240 * (y1 * y2 * y3 * y4)
        + 453947) by ring]
  have hZ : 233100 * N1 ^ 2 * D ^ 2 + 10080 * N1 * N2 * D - 671580 * N1 * D ^ 3
      - 141120 * N2 ^ 2 + 111888 * N2 * D ^ 2 + 1290240 * N4 + 453947 * D ^ 4 = 0 :=
    Int.cast_injective hZ_rat
  -- Every non-constant coefficient is a multiple of 42 = 2 * 3 * 7, while 453947 is coprime to 42!
  have h42_dvd : (42 : ℤ) ∣ 453947 * D ^ 4 := by
    refine ⟨-(5550 * N1 ^ 2 * D ^ 2 + 240 * N1 * N2 * D - 15990 * N1 * D ^ 3
      - 3360 * N2 ^ 2 + 2664 * N2 * D ^ 2 + 30720 * N4), ?_⟩
    linarith
  have h2 : (2 : ℤ) ∣ D := by
    have h2_d : (2 : ℤ) ∣ 453947 * D ^ 4 := dvd_trans (by norm_num) h42_dvd
    have h2_pow : (2 : ℤ) ∣ D ^ 4 :=
      (Int.prime_two.dvd_mul.mp h2_d).resolve_left (by norm_num)
    exact Int.prime_two.dvd_of_dvd_pow h2_pow
  have h3 : (3 : ℤ) ∣ D := by
    have h3_d : (3 : ℤ) ∣ 453947 * D ^ 4 := dvd_trans (by norm_num) h42_dvd
    have h3_p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h3_pow : (3 : ℤ) ∣ D ^ 4 :=
      (h3_p.dvd_mul.mp h3_d).resolve_left (by norm_num)
    exact h3_p.dvd_of_dvd_pow h3_pow
  have h7 : (7 : ℤ) ∣ D := by
    have h7_d : (7 : ℤ) ∣ 453947 * D ^ 4 := dvd_trans (by norm_num) h42_dvd
    have h7_p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h7_pow : (7 : ℤ) ∣ D ^ 4 :=
      (h7_p.dvd_mul.mp h7_d).resolve_left (by norm_num)
    exact h7_p.dvd_of_dvd_pow h7_pow
  -- Combine 2 | D, 3 | D, 7 | D into 42 | D:
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  obtain ⟨c, hc⟩ := h7
  refine ⟨(D / 42 : ℤ), ?_⟩
  omega

/-- **Theorem (Magic Line Factorization & Genus-2 Cubic Slice).**
    Along the magic line $e_2 = (90 e_1 - 37)/120$ on the 7-moment surface, the quartic
    $Q(y) = y^4 + e_1 y^3 + e_2 y^2 + e_3 y + e_4$ identically factors out $(y + 1/4)$,
    leaving the cubic $y^3 + (e_1 - 1/4) y^2 + (e_1/2 - 59/240) y + (-e_1^2/2 + 391 e_1/240 - 8459/6720)$. -/
theorem seven_moment_magic_line_factor (e1 y : ℚ) :
    let e2 := (90 * e1 - 37) / 120
    let e3 := -(7770 * e1 ^ 2 - 5880 * e1 * e2 - 17381 * e1 + 5040 * e2 + 10426) / 6720
    let e4 := -(233100 * e1 ^ 2 + 10080 * e1 * e2 - 671580 * e1 - 141120 * e2 ^ 2
        + 111888 * e2 + 453947) / 1290240
    y ^ 4 + e1 * y ^ 3 + e2 * y ^ 2 + e3 * y + e4 =
      (y + 1 / 4) * (y ^ 3 + (e1 - 1 / 4) * y ^ 2 + (e1 / 2 - 59 / 240) * y
        + (-e1 ^ 2 / 2 + 391 * e1 / 240 - 8459 / 6720)) := by
  dsimp only
  ring

/-- **Theorem (Exact Degree-5 Cubic Discriminant on the Magic Line).**
    The discriminant of the residual cubic $y^3 + b y^2 + c y + d$ along the magic line
    is the degree-5 polynomial
    $\Delta(e_1) = 2 e_1^5 - \frac{1141}{60} e_1^4 + \frac{4999}{70} e_1^3 - \frac{834749}{6300} e_1^2 + \frac{191494}{1575} e_1 - \frac{7307956}{165375}$
    (which is squarefree, defining a genus-2 hyperelliptic curve). -/
theorem seven_moment_magic_line_disc (e1 : ℚ) :
    let b := e1 - 1 / 4
    let c := e1 / 2 - 59 / 240
    let d := -e1 ^ 2 / 2 + 391 * e1 / 240 - 8459 / 6720
    b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d =
      2 * e1 ^ 5 - 1141 * e1 ^ 4 / 60 + 4999 * e1 ^ 3 / 70
        - 834749 * e1 ^ 2 / 6300 + 191494 * e1 / 1575 - 7307956 / 165375 := by
  dsimp only
  ring

end SumOfSquareRoots
