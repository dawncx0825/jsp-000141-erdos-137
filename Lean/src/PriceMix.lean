import PriceSynchronize
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J α β : Type} [Fintype J] [Fintype α] [Fintype β]
  {c : Cut} {x : X → β → 𝓞 E} {z : Z → β → 𝓞 E}
  {L : ScaledModel v κ} {W : World L.series}

def rowsTest (hx : A.Typed c.I x) (C : α → β → 𝓞 E) (t : α → ℝ) : Test E A :=
  ∑ j, Test.tap ⟨c,(fun y => ∑ k, C j k * x y k),
    hx.post (fun a => ∑ k, C j k * a k),0⟩ (t j)

theorem rows_seen (hx : A.Typed c.I x) (C : α → β → 𝓞 E) (t : α → ℝ)
    {y : W.Val (fun _ => X)} (hy : W.Assigns (fun _ => A) y) :
    W.Sees ((rowsTest hx C t).read L) y ↔
      ∀ j, W.HasTapMod c (t j) 0 (fun i w => ∑ k, C j k * x (y i w) k) := by
  simp only [rowsTest,Test.read_sum,World.sees_finset_sup,Test.read_tap,Tap.sees_read,
    hy,true_and,Finset.mem_univ,forall_true_left]

omit [NumberField E] [Finite X] [Finite Z] [Nonempty X] [Nonempty Z] [Fintype β] in
theorem addTyped (hx : A.Typed c.I x) (hz : B.Typed c.I z) :
    (A.prod B).Typed c.I (fun y => x y.1 + z y.2) :=
  fun _ _ h => congrArg₂ (· + ·) (hx h.1) (hz h.2)

theorem back_rows (hx : A.Typed c.I x) (hz : B.Typed c.I z)
    (C : α → β → 𝓞 E) (t : α → ℝ) :
    ((rowsTest hx C t).read L).left (fun _ => B) ≤
      (rowsTest (addTyped hx hz) C t).read L ⊔
      ((rowsTest hz C t).read L).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W y hy => World.sees_left.mpr ⟨hy.assigns,?_⟩
  have h := World.assigns_prod.mp hy.assigns
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp hy
  apply (rows_seen hx C t h.1).mpr
  intro j
  have he := ((rows_seen (addTyped hx hz) C t hy.assigns).mp h₁ j).sub
    ((rows_seen hz C t h.2).mp (World.sees_right.mp h₂).2 j)
  simpa only [Pi.sub_def,Pi.add_apply,mul_add,sum_add_distrib,add_sub_cancel_right] using he
end
end Erdos137.Price
#print axioms Erdos137.Price.back_rows
