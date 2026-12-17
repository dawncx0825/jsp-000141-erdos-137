import PriceMix
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {J α β : Type} [Fintype J] [Fintype α] [Fintype β]
  {c : J → Cut} {x : J → X → β → 𝓞 E} {z : J → Z → β → 𝓞 E}
  {L : ScaledModel v κ} {W : World L.series}
  (hx : ∀ i, A.Typed (c i).I (x i)) (hz : ∀ i, B.Typed (c i).I (z i))
  (C : α → β → 𝓞 E) (t : J → α → ℝ) (T : Test E A) (U : Test E B)

def alone := T + ∑ i, rowsTest (hx i) C (t i)
def mixed := (T.pull Env.local_fst + U.pull Env.local_snd) +
  ∑ i, rowsTest (addTyped (hx i) (hz i)) C (t i)

theorem mixed_seen {y : W.Val (fun _ => X × Z)}
    (h : W.Sees ((mixed hx hz C t T U).read L) y) :
    W.Sees (T.read L) (fun i w => (y i w).1) ∧
    W.Sees (U.read L) (fun i w => (y i w).2) ∧
    ∀ j a, W.HasTapMod (c j) (t j a) 0
      (fun i w => ∑ k, C a k * (x j (y i w).1 k + z j (y i w).2 k)) := by
  rw [mixed,Test.read_add,Test.read_add,Test.read_pull,Test.read_pull,Test.read_sum] at h
  obtain ⟨h₁,h₂⟩ := World.sees_sup.mp h
  obtain ⟨ht,hu⟩ := World.sees_prod.mp h₁
  exact ⟨ht,hu,fun j => (rows_seen _ _ _ h₂.assigns).mp ((World.sees_finset_sup.mp h₂).2 j (mem_univ _))⟩

theorem mixed_recover :
    ((alone hx C t T).read L).left (fun _ => B) ≤
      (mixed hx hz C t T U).read L ⊔
      ((∑ i, rowsTest (hz i) C (t i)).read L).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W y hy => World.sees_left.mpr ⟨hy.assigns,?_⟩
  obtain ⟨hm,hz'⟩ := World.sees_sup.mp hy
  obtain ⟨ht,hu,h⟩ := mixed_seen hx hz C t T U hm
  rw [alone,Test.read_add,Test.read_sum,World.sees_sup,World.sees_finset_sup]
  refine ⟨ht,ht.assigns,fun i _ => (rows_seen _ _ _ ht.assigns).mpr fun j => ?_⟩
  have h₂ := (World.sees_right.mp hz').2
  rw [Test.read_sum,World.sees_finset_sup] at h₂
  have he := (h i j).sub ((rows_seen _ _ _ hu.assigns).mp (h₂.2 i (mem_univ _)) j)
  simpa only [Pi.sub_def,mul_add,sum_add_distrib,add_sub_cancel_right] using he

theorem mixed_price [Profiles] (P : WindowPrice.System E) (hk : 0 < κ)
    (F : J → Test E B) (g : J → ℝ)
    (hp : ∀ L : ScaledModel v κ, ∀ i,
      CanPay ((mixed hx hz C t T U).read L) ((F i).read L) (g i)) :
    (P.W v κ).cost (alone hx C t T) + (P.W v κ).cost (U + ∑ i, F i) ≤
      (P.W v κ).cost (mixed hx hz C t T U) + ∑ i, g i := by
  refine paid_exchange P hk _ _ _ F g ?_ hp (fun _ => ⟨_,mixed_recover hx hz C t T U⟩)
  intro L
  refine Read.le_iff.mpr fun W y hy => World.sees_right.mpr ⟨hy.assigns,?_⟩
  exact (mixed_seen hx hz C t T U hy).2.1
end
end Erdos137.Price
#print axioms Erdos137.Price.mixed_price
