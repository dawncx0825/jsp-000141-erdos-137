import ScalarFrameCarryCertified
import ScalarFrameCarryEnd
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



open Jets

namespace Context
variable {J Q₀ : Type} [Fintype J] [Fintype Q₀] {n : ℕ} (C : Context K J)
  (hn : 0 < n) (d : J → ℕ) {u : Fin n → ℕ} {H : ℝ}
  {S : Sector} {x : X → Q₀ → Vec K n} (hx : A.Typed S x)

theorem read_ask (h : C.Moduli d u) (hu : ∀ j, u j ≠ 0)
    {W : World L.series} {z : W.Val (fun _ => X)}
    (hz : W.Sees ((outputs (ask K Q₀ n S u H) hx).read L) z) (q : Q₀) :
    W.At (up H) (fun i w => C.reduce hn d (x (z i w) q)) := by
  have h0 : W.At (up H) (fun i w j => modO (u j) (x (z i w) q j)) := by
    refine World.at_pi.mpr fun j => ?_
    letI : NeZero (u j) := ⟨hu j⟩
    have hq : W.HasTapMod (.full S) H (u j) (fun i w => x (z i w) q j) :=
      (read_outputs _ hx hz.assigns).mp hz (q,j)
    exact hq.at_mod hq.typed
  exact h0.of_factors (.of_forall fun i w t he =>
    (C.coordinates hn d h _ _).mpr (fun j => congrFun he j))

end Context

namespace Twin
variable (t : Twin P Q L e) {I J Q₀ : Type} [Fintype J] [Fintype Q₀] {n : ℕ}
  (C : Context K J) (hn : 0 < n) (d : J → ℕ) {u : Fin n → ℕ} {H : ℝ}
  {S : Sector} {x : P.Y → Q₀ → Vec K n} (hx : P.env.Typed S x)
  (r : I → Column t.q.work.Y)

theorem literal_ask (h : C.Moduli d u) (hu : ∀ j, u j ≠ 0)
    (ht : ∀ i, (r i).h = H) (q : I → Q₀)
    (hr : ∀ i z z', C.reduce hn d (x (t.q.work.proj z) (q i)) =
      C.reduce hn d (x (t.q.work.proj z') (q i)) → (r i).raw z = (r i).raw z') :
    t.Literal r ((P.aux + outputs (Context.ask K Q₀ n S u H) hx).read L) := by
  intro W z hz
  rw [Test.read_add,World.sees_sup] at hz
  refine ⟨hz.1,fun i => ?_⟩
  rw [ht]
  exact (C.read_ask hn d hx h hu hz.2 (q i)).of_factors
    (.of_forall fun _ _ _ he => hr i _ _ he)

theorem clean_forest (F : Forest L Q.env)
    (haux : ∀ (W : World L.series) (z : W.Val (fun _ => Q.Y)),
      W.Sees (Q.aux.read L) z →
      ∀ i, W.Sees (F.U i) (fun j w => F.pair (z j w) i))
    (idx : F.I → I) (ht : ∀ i, (r (idx i)).h = F.top i)
    (hc : ∀ i z z', (r (idx i)).clean z = (r (idx i)).clean z' →
      F.x i (F.pair (t.q.send z) i) = F.x i (F.pair (t.q.send z') i)) :
    t.Pure r F.observations := by
  intro W z hz h
  rw [Forest.observations,World.sees_comap (.of_forall fun _ => F.iso.local),World.sees_pi]
  refine ⟨hz.assigns,fun i => ?_⟩
  have hm := haux W _ hz i
  rw [World.sees_sup,named,World.sees_tap,← ht i]
  exact ⟨hm,hm.assigns,(h (idx i)).of_factors (.of_forall fun _ _ _ he => hc i _ _ he)⟩
end Twin

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
