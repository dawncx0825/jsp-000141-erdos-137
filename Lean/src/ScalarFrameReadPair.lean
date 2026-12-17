import ScalarFrameAuxTaps

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {X Y : Type} [Finite X] [AddCommGroup X] [Finite Y] [AddCommGroup Y]
  {Z : Type} [Finite Z] [Nonempty Z] {t d : ℝ}

def two (A : BProbe L I (fun _ => X)) (B : BProbe L I (fun _ => Y)) :
    BProbe L I (fun _ => X × Y) :=
  A.pull (fun _ => AddMonoidHom.fst X Y) ⊔ B.pull (fun _ => AddMonoidHom.snd X Y)

theorem read_two (A : BProbe L I (fun _ => X)) (B : BProbe L I (fun _ => Y))
    (f : Z → X) (g : Z → Y) :
    (two A B).read (fun _ w => (f w,g w)) =
      A.read (fun _ => f) ⊔ B.read (fun _ => g) := by
  rw [two,read_sup,read_pull,read_pull]
  rfl

theorem ceil_two {A : BProbe L I (fun _ => X)} {B : BProbe L I (fun _ => Y)}
    (ht : 0 ≤ t) (ha : A.Ceil t) (hb : B.Ceil t) :
    (two A B).Ceil t :=
  (ha.pull ht _).sup (hb.pull ht _)

variable {α : Type} [Fintype α] (F : α → Type) [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]

theorem ceil_aux (L : Series u) (I : Sector) (δ : α → ℝ) (hd : 0 ≤ d) (ht : d ≤ t)
    (hδ : ∀ i, 0 ≤ δ i ∧ d + δ i ≤ t) :
    (auxTaps F L I d δ).Ceil t :=
  ceil_finset_sup (hd.trans ht) fun i _ =>
    ((ceil_tap (add_nonneg hd (hδ i).1)).mono (hδ i).2).pull (hd.trans ht) _

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
    {b : Budget p} {P : Prism p K} (T : Jets.Frame L P b) (I : Sector)
    {κ H : ℝ} {B : Band} (C : Chart b κ B H)
    {μ β : Type} (U : Finset β) (m : β → ℕ)
    (S : β → Finset μ) (σ : β → μ → K →+* ℂ_[p]) (D : β → μ → Band)
    (N : ℕ) (h : β → μ → ℕ → ℝ)

theorem ceil_tower (ht : 0 ≤ t)
    (hh : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, 0 ≤ h k i j ∧ h k i j ≤ t) :
    ((tower T I C U m S σ D N h).pull T.lit).Ceil t := by
  refine Ceil.pull ?_ ht T.lit
  unfold tower
  refine ceil_finset_sup ht ?_
  intro k hk
  unfold Shifted.allLayers
  refine ceil_finset_sup ht ?_
  intro i hi
  unfold Shifted.bandLayers stack
  refine ceil_finset_sup ht ?_
  intro j hj
  exact (T.ceil_jet I (m k,σ k i) (j+1) (C.wants (D:=D k i) (hh k hk i hi j (mem_range.mp hj)).1).1).mono
    (hh k hk i hi j (mem_range.mp hj)).2

end
end Erdos137.Scalar.Frame.Cold
