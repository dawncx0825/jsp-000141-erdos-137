import ScalarFrameScaledGS

namespace Erdos137.Scalar.Frame.Cold
open Finset Matrix NumberField
open scoped Classical BigOperators
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ}

theorem diagonal_bound (A : Matrix (Fin n) I ℂ) (W : Matrix I (Fin n) ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (hA : A * W = 1) (hd : U i i = 1) (S : I → ℝ) (_hS : ∀ j, 0 < S j)
    {r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D)
    (he : (∑ j, ‖(U * A) i j‖ ^ 2 * S j ^ 2) = r ^ 2)
    (hw : ∀ j, ‖W j i‖ * (Fintype.card I * D) ≤ S j) (hn : 0 < Fintype.card I) :
    D ≤ r := by
  have hs (j : I) : ‖(U * A) i j‖ * S j ≤ r := by
    have hh : ‖(U * A) i j‖ ^ 2 * S j ^ 2 ≤ r ^ 2 :=
      (single_le_sum (f:=fun j => ‖(U * A) i j‖ ^ 2 * S j ^ 2)
        (fun _ _ => by positivity) (mem_univ j)).trans_eq he
    rw [← mul_pow] at hh
    nlinarith
  have hc : 0 ≤ (Fintype.card I:ℝ) * D := by positivity
  have hp : (∑ j, (U*A) i j * W j i) = 1 := by
    rw [← Matrix.mul_apply,Matrix.mul_assoc,hA,Matrix.mul_one,hd]
  have ht : (Fintype.card I:ℝ) * D ≤ ∑ _j : I, r := by
    calc
      _ = ‖∑ j, (U*A) i j * W j i‖ * (Fintype.card I * D) := by rw [hp,norm_one,one_mul]
      _ ≤ (∑ j, ‖(U*A) i j * W j i‖) * (Fintype.card I * D) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hc
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul,mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hw j) (norm_nonneg _)).trans (hs j)
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  exact le_of_mul_le_mul_left ht (by exact_mod_cast hn)

theorem unique_lengths {f g : Fin n → ℝ}
    (hf : ∀ i, 0 < f i) (hg : ∀ i, 0 < g i)
    (he : ∀ l, (∑ i : Reverse.Before n l, Real.log (f i.val)) =
      ∑ i : Reverse.Before n l, Real.log (g i.val)) : f = g := by
  have hh (l : ℕ) : (∑ i : Fin n, if i.val < l then Real.log (f i) else 0) =
      ∑ i : Fin n, if i.val < l then Real.log (g i) else 0 := by
    rw [← sum_filter,← sum_filter]
    have e (p : Fin n → ℝ) : (∑ i ∈ univ.filter (fun i : Fin n => i.val < l), Real.log (p i)) =
        ∑ i : Reverse.Before n l, Real.log (p i.val) := by
      exact sum_subtype (p:=fun i : Fin n => i.val < l)
        (univ.filter fun i => i.val < l) (by simp) (fun i => Real.log (p i))
    rw [e,e,he]
  funext i
  have h := congrArg₂ (· - ·) (hh (i.val+1)) (hh i.val)
  have t (v : Fin n → ℝ) : (∑ j : Fin n, ((if j.val < i.val+1 then v j else 0) -
      if j.val < i.val then v j else 0)) = v i := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp
    intro j _ hj
    split_ifs <;> first | omega | exact sub_self _
  rw [← sum_sub_distrib,← sum_sub_distrib,t (fun j => Real.log (f j)),
    t (fun j => Real.log (g j))] at h
  exact Real.log_injOn_pos (hf i) (hg i) h

end
end Erdos137.Scalar.Frame.Cold
