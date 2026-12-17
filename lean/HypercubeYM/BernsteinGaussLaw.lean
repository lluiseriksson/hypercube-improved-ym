namespace HypercubeYM.BernsteinGaussLaw

/-!
# Exact Degree-(2,2,2) Bernstein Positivity Certificates for the Universal 4D
# Unit-Hypercube Gauss-Law Schur Complement `K_eff(u1, u2, u3; alpha_2)`

Pure-Init Lean 4.36.0 proofs supporting Theorem 3:
  - Exact lower-bound identities for `sigma_00(u; alpha_2)` (all `alpha_2 >= 0` and `alpha_2 >= 1/3`).
  - Non-negativity (and strict interior positivity for `alpha_2 > 1/6`) of ALL 10 distinct
    degree-(2,2,2) Bernstein coefficients of `Q(u; alpha_2)` and `sigma_00 * Tr(K_eff)(u; alpha_2)`
    for EVERY rational `alpha_2 = p/q >= 1/6` (`q > 0, 6*p >= q`).
  - Exact 1D Bernstein-to-monomial expansion lemma and universal 27-term 3D Bernstein
    non-negativity theorem over `[0, D]^3`, specialized to both `S_HC9` (`alpha_2 = 4/9`)
    and the sharp threshold `alpha_2 = 1/6`.

Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide, zero grind.
-/

private def B1D (idx : Nat) (u D : Int) : Int :=
  match idx with
  | 0 => (D - u) * (D - u)
  | 1 => 2 * u * (D - u)
  | _ => u * u

private theorem B1D_nonneg (idx : Nat) (u D : Int) (h0 : 0 ≤ u) (h1 : u ≤ D) :
    0 ≤ B1D idx u D := by
  have hDu : 0 ≤ D - u := by omega
  match idx with
  | 0 => exact Int.mul_nonneg hDu hDu
  | 1 => exact Int.mul_nonneg (Int.mul_nonneg (by omega) h0) hDu
  | _ + 2 => exact Int.mul_nonneg h0 h0

/-- Exact 1D quadratic Bernstein-to-monomial identity over `Int`:
    `c0*(D-u)^2 + c1*(2*u*(D-u)) + c2*u^2 = (c0 - 2*c1 + c2)*u^2 + (2*c1 - 2*c0)*(u*D) + c0*D^2`. -/
theorem bernstein1d_expand (c0 c1 c2 u D : Int) :
    c0 * ((D - u) * (D - u)) + c1 * (2 * u * (D - u)) + c2 * (u * u) =
    (c0 - 2 * c1 + c2) * (u * u) + (2 * c1 - 2 * c0) * (u * D) + c0 * (D * D) := by
  have h1 : (D - u) * (D - u) = D * D - 2 * (u * D) + u * u := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hc : D * u = u * D := Int.mul_comm D u
    rw [hc]; omega
  have h2 : 2 * u * (D - u) = 2 * (u * D) - 2 * (u * u) := by
    rw [Int.mul_sub]
    have ha1 : 2 * u * D = 2 * (u * D) := Int.mul_assoc 2 u D
    have ha2 : 2 * u * u = 2 * (u * u) := Int.mul_assoc 2 u u
    rw [ha1, ha2]
  rw [h1, h2]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul]
  have e1 : c0 * (2 * (u * D)) = 2 * c0 * (u * D) := by
    show c0 * (2 * (u * D)) = 2 * c0 * (u * D); ac_rfl
  have e2 : c1 * (2 * (u * D)) = 2 * c1 * (u * D) := by
    show c1 * (2 * (u * D)) = 2 * c1 * (u * D); ac_rfl
  have e3 : c1 * (2 * (u * u)) = 2 * c1 * (u * u) := by
    show c1 * (2 * (u * u)) = 2 * c1 * (u * u); ac_rfl
  rw [e1, e2, e3]
  omega

/-- Symmetric 27-term degree-(2,2,2) Bernstein polynomial evaluated on `(u1, u2, u3) in [0, D]^3`
    given its 10 distinct sorted-index coefficients `(b000, b001, b002, b011, b012, b022, b111, b112, b122, b222)`. -/
def symBernstein3D
    (b000 b001 b002 b011 b012 b022 b111 b112 b122 b222 u1 u2 u3 D : Int) : Int :=
  let B := fun i j k => B1D i u1 D * (B1D j u2 D * B1D k u3 D)
  b000 * B 0 0 0
  + b001 * (B 0 0 1 + B 0 1 0 + B 1 0 0)
  + b002 * (B 0 0 2 + B 0 2 0 + B 2 0 0)
  + b011 * (B 0 1 1 + B 1 0 1 + B 1 1 0)
  + b012 * (B 0 1 2 + B 0 2 1 + B 1 0 2 + B 1 2 0 + B 2 0 1 + B 2 1 0)
  + b022 * (B 0 2 2 + B 2 0 2 + B 2 2 0)
  + b111 * B 1 1 1
  + b112 * (B 1 1 2 + B 1 2 1 + B 2 1 1)
  + b122 * (B 1 2 2 + B 2 1 2 + B 2 2 1)
  + b222 * B 2 2 2

/-- Universal 3D Bernstein positivity lemma: if all 10 sorted-index coefficients are `>= 0`
    and `0 <= u1, u2, u3 <= D`, then `symBernstein3D >= 0`. -/
theorem symBernstein3D_nonneg
    (b000 b001 b002 b011 b012 b022 b111 b112 b122 b222 u1 u2 u3 D : Int)
    (h000 : 0 ≤ b000) (h001 : 0 ≤ b001) (h002 : 0 ≤ b002) (h011 : 0 ≤ b011) (h012 : 0 ≤ b012)
    (h022 : 0 ≤ b022) (h111 : 0 ≤ b111) (h112 : 0 ≤ b112) (h122 : 0 ≤ b122) (h222 : 0 ≤ b222)
    (hu10 : 0 ≤ u1) (hu11 : u1 ≤ D)
    (hu20 : 0 ≤ u2) (hu21 : u2 ≤ D)
    (hu30 : 0 ≤ u3) (hu31 : u3 ≤ D) :
    0 ≤ symBernstein3D b000 b001 b002 b011 b012 b022 b111 b112 b122 b222 u1 u2 u3 D := by
  have hB : ∀ i j k : Nat, 0 ≤ B1D i u1 D * (B1D j u2 D * B1D k u3 D) := fun i j k =>
    Int.mul_nonneg (B1D_nonneg i u1 D hu10 hu11)
      (Int.mul_nonneg (B1D_nonneg j u2 D hu20 hu21) (B1D_nonneg k u3 D hu30 hu31))
  unfold symBernstein3D
  have t000 : 0 ≤ b000 * (B1D 0 u1 D * (B1D 0 u2 D * B1D 0 u3 D)) := Int.mul_nonneg h000 (hB 0 0 0)
  have t001 : 0 ≤ b001 * (B1D 0 u1 D * (B1D 0 u2 D * B1D 1 u3 D) + B1D 0 u1 D * (B1D 1 u2 D * B1D 0 u3 D) + B1D 1 u1 D * (B1D 0 u2 D * B1D 0 u3 D)) :=
    Int.mul_nonneg h001 (Int.add_nonneg (Int.add_nonneg (hB 0 0 1) (hB 0 1 0)) (hB 1 0 0))
  have t002 : 0 ≤ b002 * (B1D 0 u1 D * (B1D 0 u2 D * B1D 2 u3 D) + B1D 0 u1 D * (B1D 2 u2 D * B1D 0 u3 D) + B1D 2 u1 D * (B1D 0 u2 D * B1D 0 u3 D)) :=
    Int.mul_nonneg h002 (Int.add_nonneg (Int.add_nonneg (hB 0 0 2) (hB 0 2 0)) (hB 2 0 0))
  have t011 : 0 ≤ b011 * (B1D 0 u1 D * (B1D 1 u2 D * B1D 1 u3 D) + B1D 1 u1 D * (B1D 0 u2 D * B1D 1 u3 D) + B1D 1 u1 D * (B1D 1 u2 D * B1D 0 u3 D)) :=
    Int.mul_nonneg h011 (Int.add_nonneg (Int.add_nonneg (hB 0 1 1) (hB 1 0 1)) (hB 1 1 0))
  have t012 : 0 ≤ b012 * (B1D 0 u1 D * (B1D 1 u2 D * B1D 2 u3 D) + B1D 0 u1 D * (B1D 2 u2 D * B1D 1 u3 D) + B1D 1 u1 D * (B1D 0 u2 D * B1D 2 u3 D) + B1D 1 u1 D * (B1D 2 u2 D * B1D 0 u3 D) + B1D 2 u1 D * (B1D 0 u2 D * B1D 1 u3 D) + B1D 2 u1 D * (B1D 1 u2 D * B1D 0 u3 D)) :=
    Int.mul_nonneg h012 (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (hB 0 1 2) (hB 0 2 1)) (hB 1 0 2)) (hB 1 2 0)) (hB 2 0 1)) (hB 2 1 0))
  have t022 : 0 ≤ b022 * (B1D 0 u1 D * (B1D 2 u2 D * B1D 2 u3 D) + B1D 2 u1 D * (B1D 0 u2 D * B1D 2 u3 D) + B1D 2 u1 D * (B1D 2 u2 D * B1D 0 u3 D)) :=
    Int.mul_nonneg h022 (Int.add_nonneg (Int.add_nonneg (hB 0 2 2) (hB 2 0 2)) (hB 2 2 0))
  have t111 : 0 ≤ b111 * (B1D 1 u1 D * (B1D 1 u2 D * B1D 1 u3 D)) := Int.mul_nonneg h111 (hB 1 1 1)
  have t112 : 0 ≤ b112 * (B1D 1 u1 D * (B1D 1 u2 D * B1D 2 u3 D) + B1D 1 u1 D * (B1D 2 u2 D * B1D 1 u3 D) + B1D 2 u1 D * (B1D 1 u2 D * B1D 1 u3 D)) :=
    Int.mul_nonneg h112 (Int.add_nonneg (Int.add_nonneg (hB 1 1 2) (hB 1 2 1)) (hB 2 1 1))
  have t122 : 0 ≤ b122 * (B1D 1 u1 D * (B1D 2 u2 D * B1D 2 u3 D) + B1D 2 u1 D * (B1D 1 u2 D * B1D 2 u3 D) + B1D 2 u1 D * (B1D 2 u2 D * B1D 1 u3 D)) :=
    Int.mul_nonneg h122 (Int.add_nonneg (Int.add_nonneg (hB 1 2 2) (hB 2 1 2)) (hB 2 2 1))
  have t222 : 0 ≤ b222 * (B1D 2 u1 D * (B1D 2 u2 D * B1D 2 u3 D)) := Int.mul_nonneg h222 (hB 2 2 2)
  dsimp only
  omega

/-- Theorem 3 (`sigma_00` Lower Bound for ALL `alpha_2 >= 0` and Sharper Bound for `alpha_2 >= 1/3`):
    For `0 <= u1, u2, u3 <= D` and `alpha_2 = p / q` (`q > 0, p >= 0`),
    `3 * q * D^3 * sigma_00(u/D) = 4 * (3*q*D^2*(u1+u2+u3) - 2*q*D*(u1*u2+u1*u3+u2*u3) + 9*p*u1*u2*u3)`
    satisfies `>= 4 * q * D^2 * (u1+u2+u3)` for all `p >= 0`, and `>= 8 * q * D^2 * (u1+u2+u3)`
    (i.e. `sigma_00 >= (2/3) * |p_hat|^2`) whenever `3 * p >= q` (including `S_HC9` at `4/9`). -/
theorem s00_positivity_all_a2_nonneg
    (u1 u2 u3 D p q : Int)
    (hu10 : 0 ≤ u1) (hu11 : u1 ≤ D)
    (hu20 : 0 ≤ u2) (hu21 : u2 ≤ D)
    (hu30 : 0 ≤ u3) (hu31 : u3 ≤ D)
    (hp : 0 ≤ p) (hq : 0 < q) :
    let num := 3 * q * (D * D) * (u1 + u2 + u3) - 2 * q * D * (u1 * u2 + u1 * u3 + u2 * u3) + 9 * p * (u1 * (u2 * u3))
    q * (D * D) * (u1 + u2 + u3) ≤ num ∧
    (q ≤ 3 * p → 2 * q * (D * D) * (u1 + u2 + u3) ≤ num) := by
  have hD : 0 ≤ D := by omega
  have hD2 : 0 ≤ D * D := Int.mul_nonneg hD hD
  have hq0 : 0 ≤ q := by omega
  have hu123 : 0 ≤ u1 * (u2 * u3) := Int.mul_nonneg hu10 (Int.mul_nonneg hu20 hu30)
  have hDu1 : 0 ≤ D - u1 := by omega
  have hDu2 : 0 ≤ D - u2 := by omega
  have hDu3 : 0 ≤ D - u3 := by omega
  constructor
  · -- Identity: num - q*D^2*(u1+u2+u3) = q*D*(u1*(D-u2) + u2*(D-u3) + u3*(D-u1) + u1*(D-u3) + u2*(D-u1) + u3*(D-u2)) + 9*p*u1*u2*u3
    have r1 : 0 ≤ u1 * (D - u2) := Int.mul_nonneg hu10 hDu2
    have r2 : 0 ≤ u2 * (D - u3) := Int.mul_nonneg hu20 hDu3
    have r3 : 0 ≤ u3 * (D - u1) := Int.mul_nonneg hu30 hDu1
    have r4 : 0 ≤ u1 * (D - u3) := Int.mul_nonneg hu10 hDu3
    have r5 : 0 ≤ u2 * (D - u1) := Int.mul_nonneg hu20 hDu1
    have r6 : 0 ≤ u3 * (D - u2) := Int.mul_nonneg hu30 hDu2
    have hsum_r : 0 ≤ q * D * (u1 * (D - u2) + u2 * (D - u3) + u3 * (D - u1) + u1 * (D - u3) + u2 * (D - u1) + u3 * (D - u2)) :=
      Int.mul_nonneg (Int.mul_nonneg hq0 hD) (by omega)
    have hp_t : 0 ≤ 9 * p * (u1 * (u2 * u3)) := Int.mul_nonneg (by omega) hu123
    have hid :
        u1 * (D - u2) + u2 * (D - u3) + u3 * (D - u1) + u1 * (D - u3) + u2 * (D - u1) + u3 * (D - u2) =
        2 * D * (u1 + u2 + u3) - 2 * (u1 * u2 + u1 * u3 + u2 * u3) := by
      simp only [Int.mul_sub, Int.mul_add]
      have c1 : u1 * D = D * u1 := Int.mul_comm u1 D
      have c2 : u2 * D = D * u2 := Int.mul_comm u2 D
      have c3 : u3 * D = D * u3 := Int.mul_comm u3 D
      have c4 : u2 * u1 = u1 * u2 := Int.mul_comm u2 u1
      have c5 : u3 * u1 = u1 * u3 := Int.mul_comm u3 u1
      have c6 : u3 * u2 = u2 * u3 := Int.mul_comm u3 u2
      have a1 : 2 * D * u1 = 2 * (D * u1) := Int.mul_assoc 2 D u1
      have a2 : 2 * D * u2 = 2 * (D * u2) := Int.mul_assoc 2 D u2
      have a3 : 2 * D * u3 = 2 * (D * u3) := Int.mul_assoc 2 D u3
      rw [c1, c2, c3, c4, c5, c6, a1, a2, a3]; omega
    rw [hid] at hsum_r
    have heq : q * D * (2 * D * (u1 + u2 + u3) - 2 * (u1 * u2 + u1 * u3 + u2 * u3)) =
        2 * q * (D * D) * (u1 + u2 + u3) - 2 * q * D * (u1 * u2 + u1 * u3 + u2 * u3) := by
      rw [Int.mul_sub]
      have a1 : q * D * (2 * D * (u1 + u2 + u3)) = 2 * q * (D * D) * (u1 + u2 + u3) := by
        show q * D * (2 * D * (u1 + u2 + u3)) = 2 * q * (D * D) * (u1 + u2 + u3); ac_rfl
      have a2 : q * D * (2 * (u1 * u2 + u1 * u3 + u2 * u3)) = 2 * q * D * (u1 * u2 + u1 * u3 + u2 * u3) := by
        show q * D * (2 * (u1 * u2 + u1 * u3 + u2 * u3)) = 2 * q * D * (u1 * u2 + u1 * u3 + u2 * u3); ac_rfl
      rw [a1, a2]
    rw [heq] at hsum_r
    have h3 : 3 * q * (D * D) * (u1 + u2 + u3) - q * (D * D) * (u1 + u2 + u3) = 2 * q * (D * D) * (u1 + u2 + u3) := by
      have k1 : 3 * q * (D * D) * (u1 + u2 + u3) = 3 * (q * (D * D) * (u1 + u2 + u3)) := by
        show 3 * q * (D * D) * (u1 + u2 + u3) = 3 * (q * (D * D) * (u1 + u2 + u3)); ac_rfl
      have k2 : 2 * q * (D * D) * (u1 + u2 + u3) = 2 * (q * (D * D) * (u1 + u2 + u3)) := by
        show 2 * q * (D * D) * (u1 + u2 + u3) = 2 * (q * (D * D) * (u1 + u2 + u3)); ac_rfl
      rw [k1, k2]; omega
    omega
  · intro h3p
    -- Identity: num - 2*q*D^2*(u1+u2+u3) = q*(u1*(D-u2)*(D-u3) + u2*(D-u1)*(D-u3) + u3*(D-u1)*(D-u2)) + (9*p - 3*q)*u1*u2*u3
    have s1 : 0 ≤ u1 * ((D - u2) * (D - u3)) := Int.mul_nonneg hu10 (Int.mul_nonneg hDu2 hDu3)
    have s2 : 0 ≤ u2 * ((D - u1) * (D - u3)) := Int.mul_nonneg hu20 (Int.mul_nonneg hDu1 hDu3)
    have s3 : 0 ≤ u3 * ((D - u1) * (D - u2)) := Int.mul_nonneg hu30 (Int.mul_nonneg hDu1 hDu2)
    have hs : 0 ≤ q * (u1 * ((D - u2) * (D - u3)) + u2 * ((D - u1) * (D - u3)) + u3 * ((D - u1) * (D - u2))) :=
      Int.mul_nonneg hq0 (by omega)
    have hpq : 0 ≤ (9 * p - 3 * q) * (u1 * (u2 * u3)) := Int.mul_nonneg (by omega) hu123
    have hid2 :
        u1 * ((D - u2) * (D - u3)) + u2 * ((D - u1) * (D - u3)) + u3 * ((D - u1) * (D - u2)) =
        (D * D) * (u1 + u2 + u3) - 2 * D * (u1 * u2 + u1 * u3 + u2 * u3) + 3 * (u1 * (u2 * u3)) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
      have m1 : u1 * (D * D) = (D * D) * u1 := Int.mul_comm u1 (D * D)
      have m2 : u2 * (D * D) = (D * D) * u2 := Int.mul_comm u2 (D * D)
      have m3 : u3 * (D * D) = (D * D) * u3 := Int.mul_comm u3 (D * D)
      have n1 : u1 * (D * u3) = D * (u1 * u3) := by show u1 * (D * u3) = D * (u1 * u3); ac_rfl
      have n2 : u1 * (u2 * D) = D * (u1 * u2) := by show u1 * (u2 * D) = D * (u1 * u2); ac_rfl
      have n3 : u2 * (D * u3) = D * (u2 * u3) := by show u2 * (D * u3) = D * (u2 * u3); ac_rfl
      have n4 : u2 * (u1 * D) = D * (u1 * u2) := by show u2 * (u1 * D) = D * (u1 * u2); ac_rfl
      have n5 : u3 * (D * u2) = D * (u2 * u3) := by show u3 * (D * u2) = D * (u2 * u3); ac_rfl
      have n6 : u3 * (u1 * D) = D * (u1 * u3) := by show u3 * (u1 * D) = D * (u1 * u3); ac_rfl
      have p1 : u2 * (u1 * u3) = u1 * (u2 * u3) := by show u2 * (u1 * u3) = u1 * (u2 * u3); ac_rfl
      have p2 : u3 * (u1 * u2) = u1 * (u2 * u3) := by show u3 * (u1 * u2) = u1 * (u2 * u3); ac_rfl
      have k1 : 2 * D * (u1 * u2) = 2 * (D * (u1 * u2)) := Int.mul_assoc 2 D (u1 * u2)
      have k2 : 2 * D * (u1 * u3) = 2 * (D * (u1 * u3)) := Int.mul_assoc 2 D (u1 * u3)
      have k3 : 2 * D * (u2 * u3) = 2 * (D * (u2 * u3)) := Int.mul_assoc 2 D (u2 * u3)
      rw [m1, m2, m3, n1, n2, n3, n4, n5, n6, p1, p2, k1, k2, k3]
      omega
    rw [hid2] at hs
    simp only [Int.mul_add, Int.mul_sub] at hs hpq ⊢
    have e1 : q * ((D * D) * u1) = q * (D * D) * u1 := (Int.mul_assoc q (D * D) u1).symm
    have e2 : q * ((D * D) * u2) = q * (D * D) * u2 := (Int.mul_assoc q (D * D) u2).symm
    have e3 : q * ((D * D) * u3) = q * (D * D) * u3 := (Int.mul_assoc q (D * D) u3).symm
    have e4 : q * (2 * D * (u1 * u2)) = 2 * q * D * (u1 * u2) := by
      show q * (2 * D * (u1 * u2)) = 2 * q * D * (u1 * u2); ac_rfl
    have e5 : q * (2 * D * (u1 * u3)) = 2 * q * D * (u1 * u3) := by
      show q * (2 * D * (u1 * u3)) = 2 * q * D * (u1 * u3); ac_rfl
    have e6 : q * (2 * D * (u2 * u3)) = 2 * q * D * (u2 * u3) := by
      show q * (2 * D * (u2 * u3)) = 2 * q * D * (u2 * u3); ac_rfl
    have e7 : q * (3 * (u1 * (u2 * u3))) = 3 * q * (u1 * (u2 * u3)) := by
      show q * (3 * (u1 * (u2 * u3))) = 3 * q * (u1 * (u2 * u3)); ac_rfl
    have e8 : 9 * p * (u1 * (u2 * u3)) - 3 * q * (u1 * (u2 * u3)) = (9 * p - 3 * q) * (u1 * (u2 * u3)) :=
      (Int.sub_mul (9 * p) (3 * q) (u1 * (u2 * u3))).symm
    have f1 : 3 * q * (D * D) * u1 - 2 * q * (D * D) * u1 = q * (D * D) * u1 := by
      have g1 : 3 * q * (D * D) * u1 = 3 * (q * (D * D) * u1) := by show 3 * q * (D * D) * u1 = 3 * (q * (D * D) * u1); ac_rfl
      have g2 : 2 * q * (D * D) * u1 = 2 * (q * (D * D) * u1) := by show 2 * q * (D * D) * u1 = 2 * (q * (D * D) * u1); ac_rfl
      rw [g1, g2]; omega
    have f2 : 3 * q * (D * D) * u2 - 2 * q * (D * D) * u2 = q * (D * D) * u2 := by
      have g1 : 3 * q * (D * D) * u2 = 3 * (q * (D * D) * u2) := by show 3 * q * (D * D) * u2 = 3 * (q * (D * D) * u2); ac_rfl
      have g2 : 2 * q * (D * D) * u2 = 2 * (q * (D * D) * u2) := by show 2 * q * (D * D) * u2 = 2 * (q * (D * D) * u2); ac_rfl
      rw [g1, g2]; omega
    have f3 : 3 * q * (D * D) * u3 - 2 * q * (D * D) * u3 = q * (D * D) * u3 := by
      have g1 : 3 * q * (D * D) * u3 = 3 * (q * (D * D) * u3) := by show 3 * q * (D * D) * u3 = 3 * (q * (D * D) * u3); ac_rfl
      have g2 : 2 * q * (D * D) * u3 = 2 * (q * (D * D) * u3) := by show 2 * q * (D * D) * u3 = 2 * (q * (D * D) * u3); ac_rfl
      rw [g1, g2]; omega
    rw [e1, e2, e3, e4, e5, e6, e7] at hs
    omega

/-- Theorem 3 (All 10 Degree-(2,2,2) Bernstein Coefficients of `Q(u1, u2, u3; alpha_2)` are `>= 0`
    for EVERY rational `alpha_2 = p / q >= 1/6`, and all 9 non-`(0,2,2)` coefficients are
    STRICTLY `> 0` for every `alpha_2 > 1/6`!).
    Scaled uniformly by `108 * q^3` (exact common denominator since `b222` is cubic in `alpha_2 = p/q`). -/
theorem Q_bernstein_coeffs_nonneg_all_a2_ge_1_6 (p q : Int) (hq : 0 < q) (hge : q ≤ 6 * p) :
    let q3 := q * (q * q)
    let b000 := 108 * q3
    let b001 := 36 * q3
    let b002 := 12 * q3
    let b011 := 3 * (q * q) * (27 * p - q)
    let b012 := 6 * (q * q) * (9 * p - q)
    let b022 := (0 : Int)
    let b111 := 4 * (q * q) * (27 * p - 4 * q)
    let b112 := q * (216 * (p * p) - 3 * (p * q) - 5 * (q * q))
    let b122 := 8 * q * (6 * p - q) * (9 * p - q)
    let b222 := 16 * (3 * p + q) * ((6 * p - q) * (6 * p - q))
    0 < b000 ∧ 0 < b001 ∧ 0 < b002 ∧ 0 < b011 ∧ 0 < b012 ∧ b022 = 0 ∧
    0 < b111 ∧ 0 < b112 ∧ 0 ≤ b122 ∧ 0 ≤ b222 ∧
    (q < 6 * p → 0 < b122 ∧ 0 < b222) := by
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * (q * q) := Int.mul_pos hq hq2
  have hp_pos : 0 < p := by omega
  have h6p_ge : 0 ≤ 6 * p - q := by omega
  have h9p_gt : 0 < 9 * p - q := by omega
  have h27p1 : 0 < 27 * p - q := by omega
  have h27p4 : 0 < 27 * p - 4 * q := by omega
  have h3pq : 0 < 3 * p + q := by omega
  have hb112_inner : 0 < 216 * (p * p) - 3 * (p * q) - 5 * (q * q) := by
    have hprod : 0 ≤ (6 * p - q) * (72 * p + 11 * q) :=
      Int.mul_nonneg h6p_ge (by omega)
    have hfac : (6 * p - q) * (72 * p + 11 * q) + q * q = 2 * (216 * (p * p) - 3 * (p * q) - 5 * (q * q)) := by
      simp only [Int.sub_mul, Int.mul_add]
      have a1 : 6 * p * (72 * p) = 432 * (p * p) := by show 6 * p * (72 * p) = 6 * 72 * (p * p); ac_rfl
      have a2 : 6 * p * (11 * q) = 66 * (p * q) := by show 6 * p * (11 * q) = 6 * 11 * (p * q); ac_rfl
      have a3 : q * (72 * p) = 72 * (p * q) := by show q * (72 * p) = 72 * (p * q); ac_rfl
      have a4 : q * (11 * q) = 11 * (q * q) := by show q * (11 * q) = 11 * (q * q); ac_rfl
      rw [a1, a2, a3, a4]; omega
    omega
  refine ⟨by omega, by omega, by omega, ?_, ?_, rfl, ?_, Int.mul_pos hq hb112_inner, ?_, ?_, ?_⟩
  · exact Int.mul_pos (by omega) h27p1
  · exact Int.mul_pos (by omega) h9p_gt
  · exact Int.mul_pos (by omega) h27p4
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) h6p_ge) (by omega)
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg h6p_ge h6p_ge)
  · intro hlt
    have h6p_gt : 0 < 6 * p - q := by omega
    exact ⟨Int.mul_pos (Int.mul_pos (by omega) h6p_gt) h9p_gt,
           Int.mul_pos (Int.mul_pos (by omega) h3pq) (Int.mul_pos h6p_gt h6p_gt)⟩

/-- Theorem 3 (All 10 Degree-(2,2,2) Bernstein Coefficients of `sigma_00 * Tr(K_eff)(u; alpha_2)`
    are `>= 0` for EVERY rational `alpha_2 = p / q >= 1/6`).
    Scaled uniformly by `9 * q^2` to clear all denominators over `Int`. -/
theorem Tr_bernstein_coeffs_nonneg_all_a2_ge_1_6 (p q : Int) (hq : 0 < q) (hge : q ≤ 6 * p) :
    let b000 := (0 : Int)
    let b001 := 36 * (q * q)
    let b002 := 24 * (q * q)
    let b011 := 42 * (q * q)
    let b012 := 2 * q * (27 * p + 7 * q)
    let b022 := 16 * q * (9 * p - q)
    let b111 := 27 * q * (2 * p + q)
    let b112 := 4 * q * (39 * p - 2 * q)
    let b122 := 12 * (12 * (p * p) + 19 * (p * q) - 3 * (q * q))
    let b222 := 48 * (3 * p + q) * (6 * p - q)
    b000 = 0 ∧ 0 < b001 ∧ 0 < b002 ∧ 0 < b011 ∧ 0 < b012 ∧ 0 < b022 ∧
    0 < b111 ∧ 0 < b112 ∧ 0 < b122 ∧ 0 ≤ b222 ∧
    (q < 6 * p → 0 < b222) := by
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hp_pos : 0 < p := by omega
  have h6p_ge : 0 ≤ 6 * p - q := by omega
  have hb122 : 0 < 12 * (p * p) + 19 * (p * q) - 3 * (q * q) := by
    have hprod : 0 ≤ (6 * p - q) * (6 * p + 10 * q) := Int.mul_nonneg h6p_ge (by omega)
    have hpq_pos : 0 < p * q := Int.mul_pos hp_pos hq
    have hfac : (6 * p - q) * (6 * p + 10 * q) + 3 * (p * q) + q * q =
        3 * (12 * (p * p) + 19 * (p * q) - 3 * (q * q)) := by
      simp only [Int.sub_mul, Int.mul_add]
      have a1 : 6 * p * (6 * p) = 36 * (p * p) := by show 6 * p * (6 * p) = 6 * 6 * (p * p); ac_rfl
      have a2 : 6 * p * (10 * q) = 60 * (p * q) := by show 6 * p * (10 * q) = 6 * 10 * (p * q); ac_rfl
      have a3 : q * (6 * p) = 6 * (p * q) := by show q * (6 * p) = 6 * (p * q); ac_rfl
      have a4 : q * (10 * q) = 10 * (q * q) := by show q * (10 * q) = 10 * (q * q); ac_rfl
      rw [a1, a2, a3, a4]; omega
    omega
  refine ⟨rfl, by omega, by omega, by omega, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_pos (by omega) (by omega)
  · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h6p_ge
  · intro hlt
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

/-- Theorem 3 (Complete Global Non-Negativity of `Q(u; alpha_2)` and `sigma_00*Tr(K_eff)(u; alpha_2)`
    for EVERY rational `alpha_2 = p / q >= 1/6` and EVERY `(u1, u2, u3) in [0, D]^3`):
    Combines `Q_bernstein_coeffs_nonneg_all_a2_ge_1_6`, `Tr_bernstein_coeffs_nonneg_all_a2_ge_1_6`,
    and `symBernstein3D_nonneg` directly into a single theorem over arbitrary `p q u1 u2 u3 D : Int`. -/
theorem universal_marginal_gaussian_link_rp_sufficiency
    (p q u1 u2 u3 D : Int)
    (hq : 0 < q) (hge : q ≤ 6 * p)
    (hu10 : 0 ≤ u1) (hu11 : u1 ≤ D)
    (hu20 : 0 ≤ u2) (hu21 : u2 ≤ D)
    (hu30 : 0 ≤ u3) (hu31 : u3 ≤ D) :
    0 ≤ symBernstein3D
          (108 * (q * (q * q))) (36 * (q * (q * q))) (12 * (q * (q * q)))
          (3 * (q * q) * (27 * p - q)) (6 * (q * q) * (9 * p - q)) 0
          (4 * (q * q) * (27 * p - 4 * q)) (q * (216 * (p * p) - 3 * (p * q) - 5 * (q * q)))
          (8 * q * (6 * p - q) * (9 * p - q)) (16 * (3 * p + q) * ((6 * p - q) * (6 * p - q)))
          u1 u2 u3 D ∧
    0 ≤ symBernstein3D
          0 (36 * (q * q)) (24 * (q * q))
          (42 * (q * q)) (2 * q * (27 * p + 7 * q)) (16 * q * (9 * p - q))
          (27 * q * (2 * p + q)) (4 * q * (39 * p - 2 * q))
          (12 * (12 * (p * p) + 19 * (p * q) - 3 * (q * q))) (48 * (3 * p + q) * (6 * p - q))
          u1 u2 u3 D := by
  have ⟨q1, q2, q3, q4, q5, _, q7, q8, q9, q10, _⟩ := Q_bernstein_coeffs_nonneg_all_a2_ge_1_6 p q hq hge
  have ⟨_, t2, t3, t4, t5, t6, t7, t8, t9, t10, _⟩ := Tr_bernstein_coeffs_nonneg_all_a2_ge_1_6 p q hq hge
  exact ⟨
    symBernstein3D_nonneg _ _ _ _ _ _ _ _ _ _ u1 u2 u3 D
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) q9 q10 hu10 hu11 hu20 hu21 hu30 hu31,
    symBernstein3D_nonneg _ _ _ _ _ _ _ _ _ _ u1 u2 u3 D
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) t10 hu10 hu11 hu20 hu21 hu30 hu31
  ⟩

/-- Corner evaluations of `108 * 9^3 * Q_hc9` (`p = 4, q = 9`, where `108 * 9^3 = 78732 = 108 * 729`):
    Exact vanishing at `(D, D, 0)` and exact value `75600 * D^6 = (108 * 700) * D^6` at `(D, D, D)`
    (giving `Q_hc9(1, 1, 1) = 75600 / 78732 = 700 / 729 > 0`). -/
theorem Q_hc9_exact_corner_values (D : Int) :
    symBernstein3D
      (108 * (9 * (9 * 9))) (36 * (9 * (9 * 9))) (12 * (9 * (9 * 9)))
      (3 * (9 * 9) * (27 * 4 - 9)) (6 * (9 * 9) * (9 * 4 - 9)) 0
      (4 * (9 * 9) * (27 * 4 - 4 * 9)) (9 * (216 * (4 * 4) - 3 * (4 * 9) - 5 * (9 * 9)))
      (8 * 9 * (6 * 4 - 9) * (9 * 4 - 9)) (16 * (3 * 4 + 9) * ((6 * 4 - 9) * (6 * 4 - 9)))
      D D 0 D = 0 ∧
    symBernstein3D
      (108 * (9 * (9 * 9))) (36 * (9 * (9 * 9))) (12 * (9 * (9 * 9)))
      (3 * (9 * 9) * (27 * 4 - 9)) (6 * (9 * 9) * (9 * 4 - 9)) 0
      (4 * (9 * 9) * (27 * 4 - 4 * 9)) (9 * (216 * (4 * 4) - 3 * (4 * 9) - 5 * (9 * 9)))
      (8 * 9 * (6 * 4 - 9) * (9 * 4 - 9)) (16 * (3 * 4 + 9) * ((6 * 4 - 9) * (6 * 4 - 9)))
      D D D D = 75600 * (D * D * (D * D * (D * D))) := by
  constructor <;> simp [symBernstein3D, B1D]

/-- Corner evaluations at the exact threshold `alpha_2 = 1/6` (`p = 1, q = 6`):
    Exact vanishing at BOTH `(D, D, 0)` and `(D, D, D)`, while strictly positive at `(0, 0, 0)`. -/
theorem Q_threshold_exact_corner_values (D : Int) :
    symBernstein3D
      (108 * (6 * (6 * 6))) (36 * (6 * (6 * 6))) (12 * (6 * (6 * 6)))
      (3 * (6 * 6) * (27 * 1 - 6)) (6 * (6 * 6) * (9 * 1 - 6)) 0
      (4 * (6 * 6) * (27 * 1 - 4 * 6)) (6 * (216 * (1 * 1) - 3 * (1 * 6) - 5 * (6 * 6)))
      (8 * 6 * (6 * 1 - 6) * (9 * 1 - 6)) (16 * (3 * 1 + 6) * ((6 * 1 - 6) * (6 * 1 - 6)))
      D D 0 D = 0 ∧
    symBernstein3D
      (108 * (6 * (6 * 6))) (36 * (6 * (6 * 6))) (12 * (6 * (6 * 6)))
      (3 * (6 * 6) * (27 * 1 - 6)) (6 * (6 * 6) * (9 * 1 - 6)) 0
      (4 * (6 * 6) * (27 * 1 - 4 * 6)) (6 * (216 * (1 * 1) - 3 * (1 * 6) - 5 * (6 * 6)))
      (8 * 6 * (6 * 1 - 6) * (9 * 1 - 6)) (16 * (3 * 1 + 6) * ((6 * 1 - 6) * (6 * 1 - 6)))
      D D D D = 0 := by
  constructor <;> simp [symBernstein3D, B1D]

end HypercubeYM.BernsteinGaussLaw
