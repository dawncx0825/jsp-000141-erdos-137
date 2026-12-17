import UpOrthoBound
import UpChebMetricRows
import UpTensorLengths
namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Reverse
open scoped Classical
noncomputable section
variable {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℂ} {ν : Fin n → ℝ}
  {M : Matrix (Fin n) (Fin n) ℂ}

theorem square_row {V : Matrix (Fin n) (Fin n) ℂ} (i : Fin n) :
    (V * Vᴴ) i i = ((∑ j, ‖V i j‖ ^ 2 : ℝ):ℂ) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem gs_le (ht : A.IsLowerTriangular) (hd : ∀ j, A j j = 1)
    (hv : ∀ i j, (A*M) i j = (ν i:ℂ)*U i j) (hu : U*Uᴴ = 1)
    (B : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (hb : B i i = 1) (hl : ∀ j, i < j → B i j = 0) :
    ν i ^2 ≤ ∑ j, ‖(B*M) i j‖ ^ 2 := by
  have he : A * (M * Uᴴ) = Matrix.diagonal (fun i => (ν i:ℂ)) := by
    have h : A*M = Matrix.diagonal (fun i => (ν i:ℂ))*U := by
      ext a b; rw [diagonal_mul,hv]
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hx : (B*M*Uᴴ) i i = ν i := by
    rw [Matrix.mul_assoc,Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _),hb,one_mul,
      Calibration.triangular_cancel ht hd he i i le_rfl,if_pos rfl]
    intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [Calibration.triangular_cancel ht hd he k i h.le,if_neg hk,mul_zero]
    rw [hl k h,zero_mul]
  have he' : (∑ j, ‖(B*M*Uᴴ) i j‖ ^ 2) = ∑ j, ‖(B*M) i j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [← square_row,← square_row,conjTranspose_mul (B*M),conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,Matrix.mul_assoc (B*M) Uᴴ U,mul_eq_one_comm.mp hu,
      Matrix.mul_one]
  rw [← he']
  refine le_trans (b:=‖(B*M*Uᴴ) i i‖^2) ?_
    (single_le_sum (f:=fun j => ‖(B*M*Uᴴ) i j‖^2) (fun j _ => sq_nonneg _) (mem_univ i))
  simp [hx,sq_abs]
end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.gs_le

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Reverse
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

@[simp] theorem symm_addNat (i : Fin n) :
    (finSumFinEquiv (m:=n) (n:=n)).symm (i.addNat n) = Sum.inr i := by
  have he : i.addNat n = Fin.natAdd n i := Fin.ext (Nat.add_comm _ _)
  rw [he]
  exact finSumFinEquiv_symm_apply_natAdd i

def couple (a : Bool) (M : Matrix (Fin n) (Fin n) (𝓞 E)) :=
  (fromBlocks M (if a then M else 0) 0 1).submatrix
    (finSumFinEquiv (m:=n) (n:=n)).symm (finSumFinEquiv (m:=n) (n:=n)).symm

def jointSizes (s : Fin n → ℝ) (δ : ℝ) :=
  Sum.elim s (fun _ : Fin n => δ) ∘ (finSumFinEquiv (m:=n) (n:=n)).symm

theorem couple_det (a : Bool) (M : Matrix (Fin n) (Fin n) (𝓞 E)) :
    (couple a M).det = M.det := by
  rw [couple,det_submatrix_equiv_self,det_fromBlocks_zero₂₁,det_one,mul_one]

def firstRows (A : Matrix (Fin n) (Fin n) ℂ) :=
  (fromBlocks A (0 : Matrix (Fin n) (Fin n) ℂ) 0 (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

theorem firstRows_lower (A : Matrix (Fin n) (Fin n) ℂ) (ht : A.IsLowerTriangular)
    (i : Fin n) (j : Fin (n+n)) (hj : i.castAdd n < j) :
    firstRows A (i.castAdd n) j = 0 := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
  rcases j with j|j
  · change i < j at hj
    simp [firstRows,ht hj]
  simp [firstRows]

theorem firstRows_diag (A : Matrix (Fin n) (Fin n) ℂ) (hd : ∀ i, A i i = 1)
    (i : Fin n) : firstRows A (i.castAdd n) (i.castAdd n) = 1 := by
  simp [firstRows,hd]

variable (A : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) (𝓞 E))
  (σ : E →+* ℂ) (s : Fin n → ℝ) (δ : ℝ) (a : Bool)

theorem firstRows_product (i : Fin n) (j : Fin n ⊕ Fin n) :
    (firstRows A * Cold.squareRows (couple a M) (Equiv.refl _) σ (jointSizes s δ))
      (i.castAdd n) (finSumFinEquiv j) =
      Sum.elim (fun l => (A * Cold.overC M σ) i l * (s l:ℂ))
        (fun l => if a then (A * Cold.overC M σ) i l * (δ:ℂ) else 0) j := by
  rw [Matrix.mul_apply,← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),
    Fintype.sum_sum_type]
  simp only [firstRows,submatrix_apply,Equiv.symm_apply_apply,finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₂,Matrix.zero_apply,zero_mul,sum_const_zero,add_zero,fromBlocks_apply₁₁,
    Cold.squareRows,mul_diagonal,Equiv.refl_apply,id_eq,Cold.overC,Matrix.map_apply,couple,
    jointSizes,Function.comp_apply]
  cases j <;> cases a <;>
    simp [Matrix.mul_apply,sum_mul,mul_assoc]

theorem firstRows_energy (i : Fin n) (hs : ∀ j, 1 ≤ s j) :
    (∑ j, ‖(firstRows A * Cold.squareRows (couple a M) (Equiv.refl _) σ
      (jointSizes s δ)) (i.castAdd n) j‖ ^ 2) ≤
    (1+δ^2) * ∑ j, ‖(A * Cold.overC M σ) i j‖ ^ 2 * s j ^ 2 := by
  rw [← Equiv.sum_comp (finSumFinEquiv (m:=n) (n:=n)),Fintype.sum_sum_type,
    ← sum_add_distrib,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h : 1 ≤ s j ^2 := one_le_pow₀ (hs j)
  have hn := mul_le_mul_of_nonneg_left h (show 0 ≤ ‖(A * Cold.overC M σ) i j‖^2*δ^2 by
    positivity)
  cases a <;> simp only [firstRows_product,Sum.elim_inl,Sum.elim_inr,ite_true,
    Bool.false_eq_true,ite_false,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,norm_zero] <;> nlinarith [show 0 ≤ ‖(A * Cold.overC M σ) i j‖^2*δ^2 by positivity]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.firstRows_energy

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Reverse
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  (M : Matrix (Fin n) (Fin n) (𝓞 E)) (σ : E →+* ℂ) (s : Fin n → ℝ)
  (δ : ℝ) (a : Bool)

def rowGamma (i : Fin n) :=
  let B := Cold.squareRows M (Equiv.refl _) σ s
  logNorm (Reverse.front B (i.val+1)) - logNorm (Reverse.front B i.val)

theorem rowGamma_eq (ν : Fin n → ℝ)
    (he : ∀ l, logNorm (Reverse.front (Cold.squareRows M (Equiv.refl _) σ s) l) =
      ∑ i : Before n l, Real.log (ν i.val)) (i : Fin n) :
    rowGamma M σ s i = Real.log (ν i) := by
  have hh (l : ℕ) : logNorm (Reverse.front (Cold.squareRows M (Equiv.refl _) σ s) l) =
      ∑ i : Fin n, if i.val < l then Real.log (ν i) else 0 := by
    rw [he,← sum_filter]
    exact (sum_subtype (p:=fun i : Fin n => i.val < l)
      (univ.filter fun i => i.val < l) (by simp) (fun i => Real.log (ν i))).symm
  simp only [rowGamma,hh,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  have e : (j.val < i.val+1) = (j.val < i.val) := by simp only [eq_iff_iff]; omega
  simp only [e,sub_self]

set_option maxHeartbeats 720000 in
theorem reserve_upper (hm : M.det ≠ 0) (hs : ∀ i, 1 ≤ s i) (hδ : 0 < δ)
    (i : Fin n) :
    rowGamma (couple a M) σ (jointSizes s δ) (i.castAdd n) ≤
    rowGamma M σ s i + Real.log (1+δ^2)/2 := by
  have h₀ (i) : 0 < s i := zero_lt_one.trans_le (hs i)
  have h₁ (j) : 0 < jointSizes s δ j := by
    simp only [jointSizes,Function.comp_apply]
    cases finSumFinEquiv.symm j
    · exact h₀ _
    exact hδ
  obtain ⟨A,ν,ht,hd,hp,hv,hvol⟩ := Cold.scaled_gs M (Equiv.refl _) σ s h₀
    (show M.det ≠ 0 from hm)
  have hf : ((couple a M).submatrix id (Equiv.refl _)).det ≠ 0 := by
    change (couple a M).det ≠ 0
    rw [couple_det]; exact hm
  let Y := Cold.squareRows (couple a M) (Equiv.refl _) σ (jointSizes s δ)
  have hy : Y.det ≠ 0 := Cold.square_ne _ _ _ _ h₁ hf
  obtain ⟨B,V,μ,ht',hd',hp',hv',hu',_⟩ := triangular_basis Y hy
  have he := gs_le ht' hd' hv' hu' (firstRows A) (i.castAdd n)
    (firstRows_diag A hd i) (firstRows_lower A ht i)
  have hsq := he.trans (firstRows_energy A M σ s δ a i hs)
  rw [hv] at hsq
  have hl := Real.log_le_log (pow_pos (hp' _) 2) hsq
  rw [Real.log_pow,Real.log_mul (by positivity) (pow_pos (hp i) _).ne',Real.log_pow] at hl
  rw [rowGamma_eq _ _ _ μ (front_volume _ _ _ _ ht' hd' hp' hv' hu'),
    rowGamma_eq _ _ _ ν hvol]
  norm_num at hl
  linarith only [hl]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.reserve_upper

namespace Erdos137.Price.D5
open NumberField Finset Matrix Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Module Clear
open scoped Classical
noncomputable section
variable {n : ℕ} {E : Type} [Field E] [NumberField E]
  (M : Matrix (Fin n) (Fin n) (𝓞 E))
  (q : Fin (n+n) → ℕ) (hq : ∀ j : Fin n, q (Fin.natAdd n j) = 0)

theorem mixed_agree (l : ℕ) (hl : l ≤ n)
    (x : Fin (n+n) → E) (hx : x ∈ fieldSpan (initial (couple true M) l))
    (i : Fin n) : x (i.castAdd n) = x (Fin.natAdd n i) := by
  let g : (Fin (n+n) → E) →ₗ[E] E :=
    (LinearMap.proj (i.castAdd n) : (Fin (n+n) → E) →ₗ[E] E) -
      (LinearMap.proj (Fin.natAdd n i) : (Fin (n+n) → E) →ₗ[E] E)
  have hs : fieldSpan (initial (couple true M) l) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    obtain ⟨y,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective j
    rcases y with y|y
    · simp [g,liftRows,couple]
    change n+y.val < l at hj
    omega
  exact sub_eq_zero.mp (show x (i.castAdd n) - x (Fin.natAdd n i) = 0 from hs hx)

include hq in
theorem reserve_blank (k : ℕ) (x : Fin (n+n) → E)
    (hx : x ∈ fieldSpan (selectors E q (k+1))) (i : Fin n) :
    x (Fin.natAdd n i) = 0 := by
  let g : (Fin (n+n) → E) →ₗ[E] E := LinearMap.proj (Fin.natAdd n i)
  have hs : fieldSpan (selectors E q (k+1)) ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    have he : Fin.natAdd n i ≠ j.val := by
      intro h
      have hj := j.property
      rw [← h,hq] at hj
      omega
    change algebraMap (𝓞 E) E ((Pi.single j.val 1 : Fin (n+n) → 𝓞 E) (Fin.natAdd n i)) = 0
    rw [Pi.single_eq_of_ne he,map_zero]
  exact hs hx

include hq in
theorem mixed_meet (k l : ℕ) (hl : l ≤ n) :
    fieldSpan (selectors E q (k+1)) ⊓ fieldSpan (initial (couple true M) l) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  change x = 0
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=n)).surjective i
  rcases j with j|j
  · exact (mixed_agree M l hl x hx.2 j).trans (reserve_blank q hq k x hx.1 j)
  exact reserve_blank q hq k x hx.1 j

include hq in
theorem mixed_zero (N : ℕ) (i : Fin n) :
    pivotSum (couple true M) (selectors E q) N (i.castAdd n) = 0 := by
  unfold pivotSum
  refine sum_eq_zero fun k _ => ?_
  rw [mixed_meet M q hq k _ (show (i.castAdd n).val+1 ≤ n from i.isLt),
    mixed_meet M q hq k _ (show (i.castAdd n).val ≤ n from i.isLt.le),sub_self]

end
end Erdos137.Price.D5
#print axioms Erdos137.Price.D5.mixed_zero
