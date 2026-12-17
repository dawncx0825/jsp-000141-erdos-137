import PriceBand

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E]

theorem prism_swap_le {p : Nat.Primes} (P : Prism p E) (i j : Slot p E) :
    P.w j (P.eta i) ≤ P.w i (P.eta j) := by
  by_cases he : i = j
  · rw [he]
  let t := P.teich i.1 (P.ev i (P.eta j))
  have ht : P.ev i t = P.ev i (P.eta j) :=
    P.ev_teich i.1 i.2 _ (P.norm_ev_le_one ..)
  have hn : t ≠ 0 := fun h => P.ev_eta_ne he (ht.symm.trans (by rw [h,map_zero]))
  have hs := P.isTeich_teich i.1 (P.ev i (P.eta j))
  have hv : P.w i (P.eta j) = P.w j t := by
    rw [← P.teich_w hs i j,Prism.w,Prism.w,ht]
  rw [hv,Prism.w,Prism.w]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  apply Real.log_le_log (norm_pos_iff.mpr (P.teich_ne hs hn j))
  obtain ⟨a,ha⟩ := (P.ker i (t-P.eta j)).mp (by rw [map_sub,ht,sub_self])
  have hy := congrArg (P.ev j) ha
  rw [map_sub,P.ev_eta_self,sub_zero,map_mul] at hy
  rw [hy,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

theorem prism_swap {p : Nat.Primes} (P : Prism p E) (i j : Slot p E) :
    P.w j (P.eta i) = P.w i (P.eta j) :=
  le_antisymm (prism_swap_le P i j) (prism_swap_le P j i)

variable [IsGalois ℚ E] [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) (P : Prism v.resPrime E) {D : ℕ}

def realSlot (x : Branch E D) : Slot v.resPrime E := (x.1.val,slotMap v x.2)

theorem realSlot_inj : Function.Injective (realSlot v (D:=D)) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) ((slotEquiv v).injective (congrArg Prod.snd h))

include hm hg hu in
theorem kernel_ge (x y : Branch E D) (h : y.1.val ≤ x.1.val) :
    kernel hζ v x y = P.w (realSlot v x) (P.eta (realSlot v y)) := by
  have hprice : P.w (realSlot v x) (P.eta (realSlot v y)) =
      exactFee v P y.1.val (x.1.val-y.1.val) y.2 x.2 / (v.resPrime.val:ℝ)^x.1.val := by
    simp only [Prism.w,realSlot,exactFee,Nat.add_sub_of_le h]
  rw [hprice,kernel,bandKernel,upward,upward,across,ite_eq_right (not_lt.mpr h),add_zero]
  rcases h.eq_or_lt with he | hl
  · rw [ite_eq_right (not_lt.mpr he.ge),zero_add,ite_eq_left (Fin.ext he.symm),
      Nat.sub_eq_zero_of_le he.ge,exact_same hζ hm hg hu,sigma_symm]
  · rw [ite_eq_left hl,ite_eq_right (Ne.symm (Fin.ne_of_val_ne hl.ne)),add_zero,
      exact_shift v P (parameter_depth hζ hm hg hu v) _ _ (Nat.sub_pos_of_lt hl)]

include hm hg hu in
theorem kernel_eq (x y : Branch E D) :
    kernel hζ v x y = P.w (realSlot v x) (P.eta (realSlot v y)) := by
  rcases le_total y.1.val x.1.val with h|h
  · exact kernel_ge hζ hm hg hu v P x y h
  · rw [kernel_symm,kernel_ge hζ hm hg hu v P y x h,prism_swap]

end
end Erdos137.Price
#print axioms Erdos137.Price.kernel_eq
