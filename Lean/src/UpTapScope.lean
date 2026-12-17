import UpTapContribute
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Jets ProbeCalculus Cone Filter NumberField Profile ProbeCalculus.BProbe
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Jets.Frame L.series P b} {x : W.Val (fun _ => 𝓞 K)}
variable {c : Cut} {f : ℝ → ℝ}

open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Clear
variable {s : OAI.NumberTheory.Beal.Slot K} {t : ℝ} {j : ℕ}

variable [Profiles] [IsGalois ℚ K]
  {I N : Type} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
  (M : I → N → 𝓞 K) (o : N → ℕ) (q : I → ℕ)
  (Φ : (I ⊕ N → 𝓞 K) →ₗ[𝓞 K] W.Val (fun _ => 𝓞 K))

def regular (v : FinPlace K) := ∀ (p : I → Prop) (e : N → Prop), Clears v (basisSet M p e)

theorem regular_cofinite : ∀ᶠ v in cofinite, regular M v := by
  unfold regular
  exact eventually_all.mpr fun p => eventually_all.mpr fun e => clears_cofinite (basis_finite M p e)

def scope (h b : ℕ) : Submodule K (N → K) :=
  (letters M (fun i => h ≤ q i) (fun i => o i < b)).comap (outlet K I N)

def letter (I : Type) (Y : N → 𝓞 K) : I ⊕ N → 𝓞 K := Sum.elim (fun _ => 0) Y

def SignalsAt (c : Cut) (s : OAI.NumberTheory.Beal.Slot K) (t : ℝ) (b : ℕ) : Prop :=
  (∀ i, 0 < q i → Emits L W s.σ c.J s.band (q i) t (Φ (Pi.single (.inl i) 1)) ∧
    W.Typed c.I (Φ (Pi.single (.inl i) 1)) ∧ W.At 0 (Φ (Pi.single (.inl i) 1))) ∧
  (∀ i, W.HasTapMod c t 0 (Φ (pureMatrix M (.inl i)))) ∧
  ∀ i, o i < b → W.HasTapMod c t 0 (Φ (pureMatrix M (.inr i)))

theorem feed_scope (hv : regular M v) {b : ℕ} (ht : 0 ≤ t)
    (hs : SignalsAt M o q Φ c s t b) (hj : 0 < j)
    {Y : N → 𝓞 K} (hy : liftRows (algebraMap (𝓞 K) K) Y ∈ scope M o q j b) :
    Feed W c s j t (Φ (letter I Y)) := by
  let S := basisSet M (fun i => j ≤ q i) (fun i => o i < b)
  have hr : liftRows (algebraMap (𝓞 K) K) (letter I Y) ∈
      Submodule.span K (liftRows (algebraMap (𝓞 K) K) '' S) := by
    have he : liftRows (algebraMap (𝓞 K) K) (letter I Y) =
        outlet K I N (liftRows (algebraMap (𝓞 K) K) Y) := by
      funext a; cases a <;> simp [letter,liftRows,outlet,ycoord]
    rw [he]
    exact hy
  have hw : ∀ x ∈ S, Feed W c s j t (Φ x) ∧ W.Typed c.I (Φ x) ∧ W.At 0 (Φ x) := by
    rintro _ ((⟨⟨i,hi⟩,rfl⟩|⟨i,rfl⟩)|⟨⟨i,hi⟩,rfl⟩)
    · have hm := hs.1 i (hj.trans_le hi)
      exact ⟨Feed.of_emit ht (trim hm.1 hi),hm.2⟩
    · have hm := hs.2.1 i
      exact ⟨Feed.of_tap hm,hm.typed,hm.floor⟩
    · have hm := hs.2.2 i hi
      exact ⟨Feed.of_tap hm,hm.typed,hm.floor⟩
  intro P b₀ T
  exact Feed.span Φ (hv (fun i => j ≤ q i) (fun i => o i < b) _ hr)
    (fun _ h => (hw _ h).1) (fun _ h => (hw _ h).2) T

end
end Erdos137.Taps
#print axioms Erdos137.Taps.regular_cofinite
#print axioms Erdos137.Taps.feed_scope
