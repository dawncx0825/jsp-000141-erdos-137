import ScalarFrameCutFresh

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y} {n : ℕ}
  (V : Read L (fun _ => A)) (r : Fin n → Read L (fun _ => A))

def progress (k : ℕ) : Read L (fun _ => A) :=
  V ⊔ (univ.filter fun i : Fin n => i.val < k).sup r

theorem progress_zero : progress V r 0 = V := by simp [progress]

theorem progress_last : progress V r n = V ⊔ univ.sup r := by
  simp [progress,show ∀ i : Fin n, i.val < n from Fin.isLt]

theorem progress_step (i : Fin n) : progress V r (i.val+1) = progress V r i.val ⊔ r i := by
  have h : (univ.filter fun j : Fin n => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    omega
  rw [progress,progress,h,sup_insert,← sup_assoc,sup_right_comm]

theorem progress_cost :
    (∑ i : Fin n, ((progress V r i.val ⊔ r i).cost - (progress V r i.val).cost)) =
      (V ⊔ univ.sup r).cost - V.cost := by
  simp_rw [← progress_step]
  rw [Fin.sum_univ_eq_sum_range (fun k => (progress V r (k+1)).cost - (progress V r k).cost),
    sum_range_sub (fun k => (progress V r k).cost),progress_zero,progress_last]

variable {K : Type} [Field K] [NumberField K] {c : Cut}
  {a : Fin n → Y → 𝓞 K} {H : Fin n → ℝ} {W : World L}
  {x : W.Val (fun _ => Y)} [Fact (¬ CountableInterFilter u.toFilter)]

theorem previous (ha : ∀ i, A.Typed c.I (a i)) (hH : Antitone H)
    {i : Fin n} (hx : W.Sees (progress V (fun i => Read.tapMod c (H i) 0 (a i)) i.val) x) :
    ∀ j < i, W.HasTapMod c (H i) 0 (fun l z => a j (x l z)) := by
  intro j hj
  have hp := (World.sees_finset_sup.mp (World.sees_sup.mp hx).2).2 j
    (mem_filter.mpr ⟨mem_univ _,hj⟩)
  exact ((World.sees_tapMod (ha j)).mp hp).2.mono (hH hj.le)

end
end Erdos137.Scalar.Frame.Cold
