import Target

open Matrix Finset Polynomial
namespace RankUpdate
variable {n : ℕ} {R : Type} [CommRing R]

lemma linear (A : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) (s : Finset (Fin n)) :
    (Matrix.of fun i j => A i j + (if i ∈ s then u i * v j else 0)).det =
    A.det + ∑ i ∈ s, u i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert i s hi ih =>
    let B := Matrix.of fun p j => A p j + (if p ∈ s then u p * v j else 0)
    have unchanged : (B.updateRow i v).det = (A.updateRow i v).det := by
      clear ih
      unfold B
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | @insert p s hp ih =>
        have ip : i ≠ p := fun e => hi (mem_insert.mpr (.inl e))
        have ni : i ∉ s := fun m => hi (mem_insert_of_mem m)
        let M := (Matrix.of fun a b => A a b + (if a ∈ s then u a * v b else 0)).updateRow i v
        have eq : (Matrix.of fun a b => A a b +
            (if a ∈ insert p s then u a * v b else 0)).updateRow i v =
            M.updateRow p (M p + u p • M i) := by
          ext a b
          by_cases e : a = p
          · subst a; simp [M,ip.symm,hp]
          simp [M,updateRow_apply,e]
        rw [eq,det_updateRow_add_smul_self M ip.symm]
        exact ih ni
    have eq : (Matrix.of fun a b => A a b + (if a ∈ insert i s then u a * v b else 0)) =
        B.updateRow i (B i + u i • v) := by
      ext a b
      by_cases e : a = i
      · subst a; simp [B,hi]
      simp [B,e]
    rw [eq,det_updateRow_add,det_updateRow_smul,unchanged,updateRow_eq_self,sum_insert hi]
    change B.det = _ at ih
    rw [ih]
    ring

lemma factor (P : Matrix (Fin n) (Fin n) ℂ) (h : P.rank = 1) :
    ∃ u v : Fin n → ℂ, ∀ i j, P i j = u i * v j := by
  rw [rank_eq_finrank_span_row] at h
  obtain ⟨v,_,hv⟩ := finrank_eq_one_iff'.mp h
  have r (i) : P.row i ∈ Submodule.span ℂ (Set.range P.row) :=
    Submodule.subset_span (Set.mem_range_self i)
  choose u hu using fun i => hv ⟨P.row i,r i⟩
  exact ⟨u,v.val,fun i j => (congrFun (congrArg Subtype.val (hu i)) j).symm⟩
end RankUpdate

open Finset Matrix Polynomial
namespace RankUpdate
variable {n : ℕ}
lemma jacobi (A : Matrix (Fin n) (Fin n) ℂ) :
    derivative A.charpoly = ∑ i, (A.charmatrix.updateRow i ((1 : Matrix (Fin n) (Fin n) ℂ[X]) i)).det := by
  have det (M : Matrix (Fin n) (Fin n) ℂ[X]) :
      M.det = ∑ σ : Equiv.Perm (Fin n), (↑(Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ i, M i (σ i) := by
    rw [← det_transpose,det_apply']
    simp only [transpose_apply]
  rw [charpoly,det,map_sum]
  simp_rw [det]
  rw [sum_comm (s := univ) (t := univ) (f := fun i (σ : Equiv.Perm (Fin n)) =>
    (↑(Equiv.Perm.sign σ : ℤ) : ℂ[X]) * ∏ j, (A.charmatrix.updateRow i ((1 : Matrix (Fin n) (Fin n) ℂ[X]) i)) j (σ j))]
  apply sum_congr rfl
  intro σ _
  rw [derivative_mul,derivative_intCast,zero_mul,zero_add,derivative_prod_finset,mul_sum]
  apply sum_congr rfl
  intro i _
  congr 1
  conv_rhs => rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · apply prod_congr rfl
    intro j h
    rw [updateRow_ne (mem_erase.mp h).1]
  rw [updateRow_self]
  by_cases e : i = σ i
  · rw [← e,charmatrix_apply_eq]
    simp
  rw [charmatrix_apply_ne _ _ _ e]
  simp [one_apply,e]
end RankUpdate

open Finset Polynomial
namespace RankUpdate
noncomputable def coef (k n i : ℕ) : ℂ :=
  (-1 : ℂ)^i * i.factorial * k.choose i * n.choose i / n^i
lemma extend (k n : ℕ) :
    dfKUMMu k n = ∑ i ∈ range (n+1), C (coef k n i) * X^(n-i) := by
  apply sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ (min_le_right k n))) _ _
  · intro i hi
    obtain ⟨hi,h⟩ := mem_sdiff.mp hi
    simp only [mem_range] at hi h
    have ki : k < i := by omega
    simp [coef,Nat.choose_eq_zero_of_lt ki]
  exact fun _ _ => rfl

lemma step_coef (k n i : ℕ) (hn : 0 < n) (hi : i ≤ n) :
    coef (k+1) n (i+1) = coef k n (i+1) -
      (n:ℂ)⁻¹ * (coef k n i * ((n-i : ℕ) : ℂ)) := by
  have e : (n.choose (i+1) : ℂ) * (i+1) = n.choose i * ((n:ℂ) - i) := by
    exact_mod_cast (show n.choose (i+1) * (i+1) = n.choose i * (n-i) from Nat.choose_succ_right_eq n i)
  simp only [coef,Nat.choose_succ_succ',Nat.cast_add,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ,Nat.cast_sub hi]
  have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linear_combination -(k.choose i : ℂ) * (i.factorial : ℂ) * e

lemma next_mu (k n : ℕ) (hn : 0 < n) :
    dfKUMMu (k+1) n = dfKUMMu k n - (n:ℂ)⁻¹ • derivative (dfKUMMu k n) := by
  rw [extend,extend,map_sum,smul_sum,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,← sum_sub_distrib]
  simp_rw [derivative_C_mul_X_pow, ← C_mul']
  rw [sum_range_succ, sum_range_succ' (f := fun i =>
    C (coef k n i) * X^(n-i) - C (coef (k+1) n i) * X^(n-i))]
  have z : coef (k+1) n 0 = coef k n 0 := by simp [coef]
  simp only [Nat.sub_self,Nat.cast_zero,mul_zero,map_zero,zero_mul,add_zero,z,sub_self]
  apply sum_congr rfl
  intro i hi
  rw [step_coef k n i hn (le_of_lt (mem_range.mp hi)),map_sub,map_mul,Nat.sub_sub]
  simp only [map_mul]
  ring
end RankUpdate

open Matrix Finset Polynomial
namespace RankUpdate
variable {n : ℕ}
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
noncomputable def rowMap (A : M n) (i : Fin n) : (Fin n → ℂ[X]) →ₗ[ℂ[X]] ℂ[X] where
  toFun v := (A.charmatrix.updateRow i v).det
  map_add' := det_updateRow_add _ _
  map_smul' c v := det_updateRow_smul _ _ c v

lemma change_one (A P : M n) (h : P.rank = 1) :
    (A+P).charpoly = A.charpoly -
      ∑ i, rowMap A i (fun j => C (P i j)) := by
  obtain ⟨u,v,e⟩ := factor P h
  have z : (A+P).charmatrix = Matrix.of (fun i j => A.charmatrix i j +
      (if i ∈ (univ : Finset (Fin n)) then (-C (u i))*C (v j) else 0)) := by
    ext i j : 2
    simp [charmatrix_apply,e]
    ring
  rw [charpoly,z,linear A.charmatrix (fun i => -C (u i)) (fun j => C (v j)) univ,
    sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have b : (fun j => C (P i j)) = C (u i) • (fun j => C (v j)) := by
    ext j : 1
    simp [e]
  rw [b,map_smul,neg_mul]
  rfl

lemma step (A : M n) (P : Fin n → M n) (h : ∀ i, (P i).rank = 1)
    (e : ∑ i, P i = 1) :
    ∑ i, (A + P i).charpoly = (n:ℂ) • A.charpoly - derivative A.charpoly := by
  simp_rw [fun i => change_one A (P i) (h i)]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,sum_comm,jacobi]
  congr 1
  · rw [Nat.cast_smul_eq_nsmul]
  apply sum_congr rfl
  intro i _
  rw [← map_sum]
  have b : (∑ a, fun j => C (P a i j)) = (1 : Matrix (Fin n) (Fin n) ℂ[X]) i := by
    ext j : 1
    have u := congrArg (fun a : M n => a i j) e
    simp only [Matrix.sum_apply] at u
    simp only [Finset.sum_apply,← map_sum,u]
    simp [one_apply,apply_ite C]
  rw [b]
  rfl
end RankUpdate

open Polynomial Finset
namespace RankUpdate
lemma average (k n : ℕ) (hn : 0 < n) (P : dfKUMTuple k n n)
    (s : ∀ x, ∑ a, P x a = 1) (r : ∀ x a, (P x a).rank = 1) :
    ∑ j : Fin k → Fin n, (dfKUMSelectedSum P j).charpoly =
      (n:ℂ)^k • dfKUMMu k n := by
  induction k with
  | zero =>
    simp [dfKUMSelectedSum,Matrix.charpoly_zero,dfKUMMu]
  | succ k ih =>
    let Q : dfKUMTuple k n n := fun i => P i.succ
    have h := ih Q (fun i => s i.succ) (fun i => r i.succ)
    let e := Fin.consEquiv (n := k) (fun _ => Fin n)
    have b (a : Fin n) (j : Fin k → Fin n) :
        dfKUMSelectedSum P (e (a,j)) = dfKUMSelectedSum Q j + P 0 a := by
      unfold dfKUMSelectedSum
      rw [Fin.sum_univ_succ,add_comm]
      simp [e,Fin.consEquiv,Q]
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sum_comm]
    simp_rw [b,fun j => step (dfKUMSelectedSum Q j) (P 0) (r 0) (s 0)]
    rw [sum_sub_distrib,← smul_sum,← map_sum,h,map_smul,next_mu k n hn,smul_sub,
      smul_smul,smul_smul,pow_succ]
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_assoc, mul_inv_cancel₀ nz,mul_one,mul_comm (n:ℂ)]
end RankUpdate
