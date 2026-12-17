import PriceFloor
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
/- The reserve and decoupling method follows OpenAI math (Apache 2.0),
   OAI/NumberTheory/Beal/SpectralBound and JSP300/relative/SpecExchange.
   The same joint experiment is retained throughout. -/
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Z : Type} [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] {A : Env X} {B : Env Z}
  {U : Read L (fun _ => A.prod B)} {F : Read L (fun _ => B)} {g : ℝ}

def CanPay (U : Read L (fun _ => A.prod B)) (F : Read L (fun _ => B)) (g : ℝ) : Prop :=
  ∃ Q : Read L (fun _ => B), Q.right (fun _ => A) ≤ U ∧ F.UB Q (Asymptotic.const u g)

theorem CanPay.attach (h : CanPay U F g) (T : Read L (fun _ => B))
    (ht : T.right (fun _ => A) ≤ U) :
    CanPay U (T ⊔ F) g := by
  obtain ⟨Q,hQ,hf⟩ := h
  refine ⟨T ⊔ Q,?_,hf.sup_left T⟩
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,World.sees_sup.mpr ⟨?_,?_⟩⟩
  · exact (World.sees_right.mp (Read.le_iff.mp ht W x hx)).2
  exact (World.sees_right.mp (Read.le_iff.mp hQ W x hx)).2

theorem CanPay.sum {J : Type} [Fintype J] {F : J → Read L (fun _ => B)} {g : J → ℝ}
    (h : ∀ i, CanPay U (F i) (g i)) : CanPay U (univ.sup F) (∑ i, g i) := by
  unfold CanPay at h
  choose Q hQ hf using h
  refine ⟨univ.sup Q,?_,by rw [map_sum];exact Read.ub_finset_sup fun i _ => hf i⟩
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,
    World.sees_finset_sup.mpr ⟨(World.assigns_prod.mp hx.assigns).2,fun i _ => ?_⟩⟩
  exact (World.sees_right.mp (Read.le_iff.mp (hQ i) W x hx)).2

theorem CanPay.decouple (h : CanPay U F g) {S : Read L (fun _ => A)}
    (D : Read L (fun _ => B))
    (hs : S.left (fun _ => B) ≤ U ⊔ D.right (fun _ => A)) :
    S.cost + F.cost ≤ U.cost + Asymptotic.const u g := by
  obtain ⟨Q,hQ,hf⟩ := h
  exact (add_le_add le_rfl hf.cost).trans
    ((add_assoc ..).symm.le.trans (add_le_add (Read.cost_decouple hQ D hs) le_rfl))

end
end Erdos137.Price
#print axioms Erdos137.Price.CanPay.sum
#print axioms Erdos137.Price.CanPay.decouple
