import PriceLayerFee
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset Real
open Scalar Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E]
  {α β : Type} [Fintype α] [Fintype β]
  (v : FinPlace E) (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → β → ℕ)

omit [NumberField E] in
theorem exact_balance [LinearOrder β] (q : α → ℕ) (h : β → ℕ)
    {C : Matrix α β E} {x : β → α → E} {f : ℕ → E}
    (he : ∀ b, 0 < b → ExactCut q h b C (fun i => x i.val) (f b)) :
    (∑ i, (q i:ℝ)) = ∑ j, (h j:ℝ) := by
  let N := max (univ.sup q) (univ.sup h)
  have hq (i) : q i ≤ N := (le_sup (f:=q) (mem_univ i)).trans (le_max_left _ _)
  have hh (i) : h i ≤ N := (le_sup (f:=h) (mem_univ i)).trans (le_max_right _ _)
  have eq := count_rows q hq (fun _ => 1)
  have eh := count_rows h hh (fun _ => 1)
  simp only [mul_one] at eq eh
  rw [← eq,← eh]
  refine sum_congr rfl fun b _ => ?_
  obtain ⟨e,_⟩ := (he _ (Nat.succ_pos b)).2
  exact (e.sum_comp (fun _ => (1:ℝ))).symm

def returnMass (D : Band) (τ : β → ℝ) :=
  ∑ c, ∑ i, (d c i:ℝ)*(D.len * τ i)

theorem mass_net (D : Band) (τ : β → ℝ) (H : ℝ)
    (h : ∀ c, (∑ i, (marks v r X t (V i) c:ℝ)) = ∑ j, (d c j:ℝ)) :
    totalMarked v r X t V * (D.len*H) - ∑ c, rowFee (d c) τ D H =
      returnMass r d D τ := by
  rw [totalMarked,sum_comm,sum_mul,← sum_sub_distrib,returnMass]
  refine sum_congr rfl fun c _ => ?_
  rw [h,sum_mul,rowFee,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.exact_balance
#print axioms Erdos137.Price.mass_net
