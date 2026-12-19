import Target

open scoped BigOperators
open Finset Matrix

private theorem pair_lower (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) :
    a ^ 2 + b ^ 2 - 1 < |a * b| := by
  have h1 : 0 ≤ |a| := abs_nonneg _
  have h2 : 0 ≤ |b| := abs_nonneg _
  have h3 : |a| ^ 2 = a ^ 2 := sq_abs _
  have h4 : |b| ^ 2 = b ^ 2 := sq_abs _
  rw [abs_mul]
  nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb),
    mul_nonneg h1 (sub_nonneg.mpr ha.le), mul_nonneg h2 (sub_nonneg.mpr hb.le)]

private theorem pair_bound (a b : ℝ) (ha : |a| < 1) (hb : |b| < 1) :
    |a * b| < 1 := by
  rw [abs_mul]
  nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hb.le)]

private def C : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,1,1,1,1,1;
     1,0,1,-1,-1,1;
     1,1,0,1,-1,-1;
     1,-1,1,0,1,-1;
     1,-1,-1,1,0,1;
     1,1,-1,-1,1,0]

private theorem conference : C * C.transpose = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem conference_entry (i j : Fin 6) : |C i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [C]

private theorem sign_count (a b : Fin 6 → ℝ)
    (ha : ∀ j, |a j| < 1) (hb : ∀ j, |b j| < 1)
    (na : ∑ j, a j ^ 2 = 5) (nb : ∑ j, b j ^ 2 = 5)
    (orth : ∑ j, a j * b j = 0) :
    (∑ j, if (a j < 0) ↔ (b j < 0) then (0 : ℕ) else 1) = 3 := by
  classical
  let D := univ.filter (fun j : Fin 6 => ¬ ((a j < 0) ↔ (b j < 0)))
  let S := univ.filter (fun j : Fin 6 => (a j < 0) ↔ (b j < 0))
  have hpos : ∀ j ∈ S, 0 ≤ a j * b j := by
    intro j hj
    simp only [S, mem_filter, mem_univ, true_and] at hj
    by_cases ha' : a j < 0
    · exact mul_nonneg_of_nonpos_of_nonpos ha'.le (hj.mp ha').le
    · exact mul_nonneg (le_of_not_gt ha') (le_of_not_gt (fun hb' => ha' (hj.mpr hb')))
  have hneg : ∀ j ∈ D, a j * b j ≤ 0 := by
    intro j hj
    simp only [D, mem_filter, mem_univ, true_and] at hj
    by_cases ha' : a j < 0
    · have hb' : 0 ≤ b j := le_of_not_gt (fun h => hj (iff_of_true ha' h))
      exact mul_nonpos_of_nonpos_of_nonneg ha'.le hb'
    · have hb' : b j < 0 := by
        by_contra h
        exact hj (iff_of_false ha' h)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt ha') hb'.le
  have hsum : 4 < ∑ j, |a j * b j| := by
    have h := sum_lt_sum_of_nonempty (s := univ)
      (f := fun j : Fin 6 => a j ^ 2 + b j ^ 2 - 1)
      (g := fun j : Fin 6 => |a j * b j|)
      univ_nonempty (fun j _ => pair_lower _ _ (ha j) (hb j))
    simp only [sum_sub_distrib, sum_add_distrib, na, nb, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
    linarith
  have hsplit1 : (∑ j ∈ S, a j * b j) + (∑ j ∈ D, a j * b j) = 0 := by
    rw [← orth]
    exact sum_filter_add_sum_filter_not univ _ _
  have hsplit2 : (∑ j ∈ S, |a j * b j|) + (∑ j ∈ D, |a j * b j|) =
      ∑ j, |a j * b j| := by
    exact sum_filter_add_sum_filter_not univ _ _
  have hs : (∑ j ∈ S, |a j * b j|) = ∑ j ∈ S, a j * b j :=
    sum_congr rfl (fun j hj => abs_of_nonneg (hpos j hj))
  have hd : (∑ j ∈ D, |a j * b j|) = -(∑ j ∈ D, a j * b j) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun j hj => abs_of_nonpos (hneg j hj))
  have ds : 2 < ∑ j ∈ S, |a j * b j| := by linarith
  have dd : 2 < ∑ j ∈ D, |a j * b j| := by linarith
  have hsle : (∑ j ∈ S, |a j * b j|) ≤ (S.card : ℝ) := by
    simpa using sum_le_sum (s := S) (fun j _ => (pair_bound _ _ (ha j) (hb j)).le)
  have hdle : (∑ j ∈ D, |a j * b j|) ≤ (D.card : ℝ) := by
    simpa using sum_le_sum (s := D) (fun j _ => (pair_bound _ _ (ha j) (hb j)).le)
  have hcs : 2 < S.card := by exact_mod_cast (lt_of_lt_of_le ds hsle)
  have hcd : 2 < D.card := by exact_mod_cast (lt_of_lt_of_le dd hdle)
  have hc : S.card + D.card = 6 := by
    simpa [S, D] using card_filter_add_card_filter_not (s := (univ : Finset (Fin 6)))
      (p := fun j => (a j < 0) ↔ (b j < 0))
  have hd3 : D.card = 3 := by omega
  simpa [D, card_filter, ite_not] using hd3

private theorem no_three (a b c : Fin 6 → ℝ)
  (hab : (∑ j, if (a j < 0) ↔ (b j < 0) then (0 : ℕ) else 1) = 3)
  (hbc : (∑ j, if (b j < 0) ↔ (c j < 0) then (0 : ℕ) else 1) = 3)
  (hac : (∑ j, if (a j < 0) ↔ (c j < 0) then (0 : ℕ) else 1) = 3) : False := by
  classical
  let d (u v : ℝ) : ℕ := if (u < 0) ↔ (v < 0) then 0 else 1
  have hpoint' (j : Fin 6) : d (a j) (b j) + d (b j) (c j) + d (a j) (c j) =
      2 * (if ((a j < 0) ↔ (b j < 0)) ∧ ((b j < 0) ↔ (c j < 0)) then 0 else 1) := by
    by_cases ha : a j < 0 <;> by_cases hb : b j < 0 <;> by_cases hc : c j < 0 <;>
      simp [d, ha, hb, hc]
  have h := sum_congr (s₁ := (univ : Finset (Fin 6))) rfl (fun j _ => hpoint' j)
  simp only [sum_add_distrib, ← mul_sum] at h
  change (∑ j, d (a j) (b j)) = 3 at hab
  change (∑ j, d (b j) (c j)) = 3 at hbc
  change (∑ j, d (a j) (c j)) = 3 at hac
  rw [hab, hbc, hac] at h
  omega

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  have hr : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · refine ⟨(1 / Real.sqrt 5) • C, ?_, ?_⟩
    · rw [transpose_smul, smul_mul_assoc, mul_smul_comm, conference, smul_smul, smul_smul]
      have coeff : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) * 5 = 1 := by
        field_simp
        nlinarith
      rw [coeff, one_smul]
    · intro i j
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos (by norm_num) hr)]
      exact mul_le_of_le_one_right (div_nonneg (by norm_num) hr.le) (conference_entry i j)
  · intro M hm
    by_contra! h
    let A : Matrix (Fin 6) (Fin 6) ℝ := Real.sqrt 5 • M
    have hA (i j : Fin 6) : |A i j| < 1 := by
      rw [show A i j = Real.sqrt 5 * M i j from rfl, abs_mul, abs_of_pos hr]
      simpa only [mul_comm] using (lt_div_iff₀ hr).mp (h i j)
    have hmat : A * A.transpose = (5 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
      dsimp [A]
      rw [smul_mul_assoc, mul_smul_comm, hm, smul_smul]
      rw [← pow_two, hsq]
    have hrow (i : Fin 6) : ∑ j, A i j ^ 2 = 5 := by
      have q := congrArg (fun N : Matrix (Fin 6) (Fin 6) ℝ => N i i) hmat
      simpa [Matrix.mul_apply, pow_two] using q
    have horth (i j : Fin 6) (hij : i ≠ j) : ∑ k, A i k * A j k = 0 := by
      have q := congrArg (fun N : Matrix (Fin 6) (Fin 6) ℝ => N i j) hmat
      simpa [Matrix.mul_apply, Matrix.one_apply, hij] using q
    exact no_three (A 0) (A 1) (A 2)
      (sign_count _ _ (hA 0) (hA 1) (hrow 0) (hrow 1) (horth 0 1 (by decide)))
      (sign_count _ _ (hA 1) (hA 2) (hrow 1) (hrow 2) (horth 1 2 (by decide)))
      (sign_count _ _ (hA 0) (hA 2) (hrow 0) (hrow 2) (horth 0 2 (by decide)))
