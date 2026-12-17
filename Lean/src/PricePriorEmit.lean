import PriceTyped
import PriceEmit
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X]
  {A : Env X} {v : FinPlace E} {κ : ℝ}
  {L : ScaledModel v κ} {P : Prism v.resPrime E} {b : Budget v.resPrime}
  {T : Jets.Frame L.series P b} {d : ℕ} {t : ℝ} {D : Band} {g : Strip b}

theorem prior_emit [Profiles] (I : Sector) {x : X → 𝓞 E} (hx : A.Typed I x) (Y : Test E A)
    (Z : Finset (Branch E d)) (m : Branch E d → ℕ)
    (h : Ready T) (hs : d ≤ b.shifts) (ht : 0 ≤ t)
    (hj : ∀ i ∈ Z, 2*m i ≤ b.n) (hf : g.Flat D t)
    (he : ∀ W : World L.series, ∀ y, W.Sees (Y.read L) y →
      ∀ j ∈ Z, ∃ B : Band, Emits L W j.2⁻¹ I B (m j) t (fun i w => x (y i w)) ∧
        ∀ a ∈ D, freq v κ j.1.val * a ∈ B) :
    ((assembled T I Z (realSlot v) m g).read (fun i (y : Set.range x) => T.global i y.val)).comap
      (fun _ => Set.rangeFactorization x) ≤ Y.read L := by
  rw [assembled,read_finset_sup]
  refine Read.le_iff.mpr fun W y hy => ?_
  have hm := hy.assigns.map (.of_forall fun _ => range_local hx)
  refine (World.sees_comap (.of_forall fun _ => range_local hx)).mpr
    ⟨hy.assigns, World.sees_finset_sup.mpr ⟨hm,fun j hj' => ?_⟩⟩
  obtain ⟨B,hB,hw⟩ := he W y hy j hj'
  have wants : g.Wants (freq v κ j.1.val) B t :=
    ⟨hf.ceil,fun a _ ha => hf.onBand fun hmem => ha (hw a hmem)⟩
  exact BProbe.sees_read.mpr ⟨hm,hB.has h ((Nat.le_of_lt_succ j.1.isLt).trans hs)
    ht (hj j hj') wants⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_emit
