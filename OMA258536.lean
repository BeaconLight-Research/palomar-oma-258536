module

public import Mathlib

@[expose] public section

/-!
# The Kasteleyn-Temperley-Fisher numbers K_r(n): the stated example K_1(n) = 1

The question defines, for r >= 1 and n >= 1,
`K_r(n) = prod_{l_1=1}^n ... prod_{l_r=1}^n (4 cos^2(pi l_1/(2n+1)) + ... + 4 cos^2(pi l_r/(2n+1)))`
and states as an example that `K_1(n) = 1`.

Formalized here: the definition of `K_r(n)` (as a product over all tuples `(l_1,...,l_r)` in
`{1,...,n}^r`) and the example `K_1(n) = 1` for every `n`. The asymptotics asked about for `r >= 3`,
and the quoted asymptotic `K_2(n) ~ exp(4 G n^2 / pi)`, are not formalized.

Source: https://mathoverflow.net/questions/258536
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_258536

/-- `K_r(n)`: the product over all `(l_1, ..., l_r) ∈ {1..n}^r` of
`4 cos²(π l_1/(2n+1)) + ... + 4 cos²(π l_r/(2n+1))`. -/
noncomputable def K (r n : ℕ) : ℝ :=
  ∏ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
    ∑ j : Fin r, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * n + 1)) ^ 2



end OMA.S_mo_258536

-- Problem: Kasteleyn-Temperley-Fisher numbers K_1(n) = 1
--   (https://mathoverflow.net/questions/258536)
-- Upstream: OMAStatements/S_mo_258536.lean (declaration OMA.S_mo_258536.main)

open Polynomial

private lemma X_pow_sub_one_eq_prod_primitiveRoot {m : ℕ} (hm : 0 < m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) :
    (X ^ m - 1 : ℂ[X]) = ∏ k ∈ Finset.range m, (X - C (ζ ^ k)) := by
  set P : ℂ[X] := ∏ k ∈ Finset.range m, (X - C (ζ ^ k))
  set Q : ℂ[X] := X ^ m - 1
  have hP_monic : P.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hQ_monic : Q.Monic := monic_X_pow_sub_C 1 (ne_of_gt hm)
  have hP_deg : P.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hQ_deg : Q.natDegree = m := natDegree_X_pow_sub_C
  have hdvd : P ∣ Q := by
    apply Finset.prod_dvd_of_coprime
    · intro a ha b hb hab
      have hne : ζ ^ a ≠ ζ ^ b := fun h => hab (hζ.injOn_pow ha hb h)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro k _
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  rcases hdvd with ⟨R, hQR⟩
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQR
    exact hQ_monic.ne_zero hQR
  have hR_deg : R.natDegree = 0 := by
    have hdeg := natDegree_mul hP_ne hR_ne
    rw [← hQR, hQ_deg, hP_deg] at hdeg
    omega
  have hR_lc : R.leadingCoeff = 1 := by
    have hlc := leadingCoeff_mul P R
    rw [← hQR, hQ_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR_one : R = 1 := by
    rw [eq_C_of_natDegree_eq_zero hR_deg]
    have : R.coeff 0 = 1 := by
      rw [← hR_deg]
      exact hR_lc
    rw [this, map_one]
  rw [hQR, hR_one, mul_one]

theorem OMA.S_mo_258536.main : ∀ n : ℕ, K 1 n = 1 := by
  intro n
  rw [OMA.S_mo_258536.K]
  have hred :
      (∏ l ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 n),
        ∑ j : Fin 1, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * (n : ℝ) + 1)) ^ 2) =
      ∏ l ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * (l : ℝ) / (2 * (n : ℝ) + 1)) ^ 2 := by
    refine Finset.prod_bij (fun l _ => l 0) ?_ ?_ ?_ ?_
    · intro l hl
      exact (Fintype.mem_piFinset.mp hl) 0
    · intro l1 _ l2 _ h
      ext j
      fin_cases j
      exact h
    · intro b hb
      refine ⟨fun _ => b, ?_, rfl⟩
      rw [Fintype.mem_piFinset]
      intro _
      exact hb
    · intro l _
      simp
  rw [hred]
  apply Complex.ofReal_injective
  push_cast
  set m : ℕ := 2 * n + 1
  have hm_pos : 0 < m := by omega
  have hm_ne : m ≠ 0 := by omega
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_ne
  have hfactor : ∀ l ∈ Finset.Icc 1 n,
      (4 : ℂ) * (Complex.cos (↑Real.pi * (l : ℂ) / (2 * (n : ℂ) + 1))) ^ 2 =
        (1 + ζ ^ l) * (1 + ζ ^ (m - l)) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hmC : (2 * (n : ℂ) + 1) = (m : ℂ) := by push_cast [m]; ring
    rw [hmC]
    have hζ_pow : ζ ^ l = Complex.exp (2 * ↑Real.pi * Complex.I * (l : ℂ) / (m : ℂ)) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ_inv : ζ ^ (m - l) = Complex.exp (-(2 * ↑Real.pi * Complex.I * (l : ℂ) / (m : ℂ))) := by
      have hmul : ζ ^ l * ζ ^ (m - l) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le (by omega : l ≤ m), hζ.pow_eq_one]
      have : ζ ^ (m - l) = (ζ ^ l)⁻¹ := eq_inv_of_mul_eq_one_right hmul
      rw [this, hζ_pow, ← Complex.exp_neg]
    rw [hζ_pow, hζ_inv]
    set θ : ℂ := ↑Real.pi * (l : ℂ) / (m : ℂ)
    have h2θ : 2 * ↑Real.pi * Complex.I * (l : ℂ) / (m : ℂ) = 2 * θ * Complex.I := by
      simp only [θ]; ring
    rw [h2θ]
    have hsum : Complex.exp (2 * θ * Complex.I) + Complex.exp (-(2 * θ * Complex.I)) =
        2 * Complex.cos (2 * θ) := by
      rw [Complex.cos]
      ring
    have hcos2 : Complex.cos (2 * θ) = 2 * Complex.cos θ ^ 2 - 1 := by
      rw [Complex.cos_two_mul]
    have hexp_mul : Complex.exp (2 * θ * Complex.I) * Complex.exp (-(2 * θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc (4 : ℂ) * Complex.cos θ ^ 2
        = 2 + 2 * (2 * Complex.cos θ ^ 2 - 1) := by ring
      _ = 2 + 2 * Complex.cos (2 * θ) := by rw [← hcos2]
      _ = 2 + (Complex.exp (2 * θ * Complex.I) + Complex.exp (-(2 * θ * Complex.I))) := by rw [← hsum]
      _ = 1 + Complex.exp (2 * θ * Complex.I) + Complex.exp (-(2 * θ * Complex.I)) +
            Complex.exp (2 * θ * Complex.I) * Complex.exp (-(2 * θ * Complex.I)) := by rw [hexp_mul]; ring
      _ = (1 + Complex.exp (2 * θ * Complex.I)) * (1 + Complex.exp (-(2 * θ * Complex.I))) := by ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  have hprod2 : (∏ l ∈ Finset.Icc 1 n, (1 + ζ ^ (m - l))) =
      ∏ k ∈ Finset.Icc (n + 1) (2 * n), (1 + ζ ^ k) := by
    refine Finset.prod_bij (fun l _ => m - l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl ⊢
      omega
    · intro l1 hl1 l2 hl2 h
      rw [Finset.mem_Icc] at hl1 hl2
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨m - k, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intro _ _; rfl
  rw [hprod2]
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) = Finset.Icc 1 (2 * n) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.prod_union hdisj, hunion]
  have hpoly := X_pow_sub_one_eq_prod_primitiveRoot hm_pos hζ
  have heval := congrArg (Polynomial.eval (-1 : ℂ)) hpoly
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at heval
  have hlhs : (-1 : ℂ) ^ m - 1 = -2 := by
    have : (-1 : ℂ) ^ m = -1 := by
      simp [m, pow_add, pow_mul]
    rw [this]; ring
  rw [hlhs] at heval
  have hrange : Finset.range m = insert 0 (Finset.Icc 1 (2 * n)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 (2 * n) := by simp
  rw [hrange, Finset.prod_insert h0_not_mem, pow_zero] at heval
  have hsign : (∏ k ∈ Finset.Icc 1 (2 * n), (-1 - ζ ^ k)) =
      ∏ k ∈ Finset.Icc 1 (2 * n), (1 + ζ ^ k) := by
    have h1 : (∏ k ∈ Finset.Icc 1 (2 * n), (-1 - ζ ^ k)) =
        ∏ k ∈ Finset.Icc 1 (2 * n), ((-1 : ℂ) * (1 + ζ ^ k)) := by
      refine Finset.prod_congr rfl ?_
      intro k _; ring
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard : 2 * n + 1 - 1 = 2 * n := by omega
    rw [hcard, show (-1 : ℂ) ^ (2 * n) = 1 by simp [pow_mul], one_mul]
  rw [hsign] at heval
  have h2 : (-1 - 1 : ℂ) = -2 := by norm_num
  rw [h2] at heval
  apply mul_left_cancel₀ (show (-2 : ℂ) ≠ 0 by norm_num)
  rw [mul_one, ← heval]
