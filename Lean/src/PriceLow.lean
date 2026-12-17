import PriceNetReturn
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open Scalar Erdos137.Scalar.Frame Erdos137.Relative
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois ℚ E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Jets.Frame L P b) (I : Sector)
  {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ}
  (V U : Whole m k → Actual E) (r : ℕ) (X t : ℝ)
  (d : Branch E r → Fin (n+1) → ℕ) (g : Branch E r → Gal(E/F))
  (z : Fin 2 → 𝓞 E)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E) (a : Whole m k → γ)
  (o : Fin (n+1) ⊕ Whole m k → ℕ) (C : ℝ)

omit [IsGalois ℚ E] [DecidableEq γ] [Fintype β] [Fintype γ] in
theorem sources_onto {a : α → γ} (ha : Function.Injective a) :
    Function.Surjective (AddMonoidHom.pi
      (fun i => (sources v (b:=b) a β i).toAddMonoidHom)) := by
  intro x
  refine ⟨Sum.elim (Function.extend a x (fun _ => 0)) (fun _ => 0),?_⟩
  funext i
  change (Function.extend a x (fun _ => 0)) (a i) = x i
  rw [ha.extend_apply]

def lowMain (D : Band) (τ : Fin (n+1) ⊕ Whole m k → ℝ) :=
  mainJet v T I r D (mainForm v (b:=b) r g z γ m k n) d (τ ∘ Sum.inl)

def lowAux (D : Band) (τ : Fin (n+1) ⊕ Whole m k → ℝ) :=
  exitRegister v T I U r X t (auxForm v (b:=b) γ n) D (τ ∘ Sum.inr)

def Low (L : Series u) :=
  ∃ (N : ℕ) (lag : Fin (n+1) ⊕ Whole m k → ℝ), ∀ {b : Budget v.resPrime} {P : Prism v.resPrime E}
      (T : Jets.Frame L P b) (I : Sector) (D : Band) (H : ℝ)
      (τ ν : Fin (n+1) ⊕ Whole m k → ℝ) (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ)
      (A : BProbe L I (fun _ => (γ ⊕ Fin (n+1) ⊕ Whole m k) → b.alphabet E)),
      r ≤ b.shifts → 2*N ≤ b.n → 0 ≤ H → D.hi * H ≤ b.energy →
      (∀ i, 0 ≤ τ i ∧ τ i ≤ ν i ∧ ν i ≤ H) →
      (∀ i, lag i ≤ D.lo * (ν i - τ i)) →
      gridTap I (v.resPrime.val^b.n) Y δ ≤ A →
      (∀ j i, ν j ≤ δ (.inl (a i))) →
      (∀ j i, o i < o j → ν j ≤ δ (.inr i)) →
      (actualRegister v T I V r X t (sources v (b:=b) a (Fin (n+1) ⊕ Whole m k)) D H).defect
        ((lowAux v T I (γ:=γ) U r X t D τ ⊔ lowMain v T I (γ:=γ) r d g z D τ) ⊔ A) ≤
      (∑ c, rowFee (plan v U r X t d c) τ D H) + D.width*C

set_option maxHeartbeats 1100000 in
theorem low_of_together (w : Whole m k → 𝓞 E) (fee : Branch E r → ℝ)
    (h : Together v V r X t (plan v U r X t d) w Y a
      (fun c => paidRow (g c) z (plan v U r X t d c)) (fun c => rowDen (g c) z) o fee L)
    (he : ∀ D H τ, (∑ c, accountLayer v V r X t (plan v U r X t d) w
      (fun c => rowDen (g c) z) fee D H τ c) =
      (∑ c, rowFee (plan v U r X t d c) τ D H) + D.width*C) :
    Low v V U r X t d g z Y a o C L := by
  obtain ⟨N,lag,h⟩ := h
  refine ⟨N,lag,?_⟩
  intro b P T I D H τ ν δ A hr hn hh hb ht hl hA ha ho
  rw [← he]
  exact h T I D H τ ν δ _ hr hn hh hb ht hl (hA.trans le_sup_right)
    (fun c i => (exit_main v T I (γ:=γ) U r X t d g z D hr τ c i).trans le_sup_left) ha ho

end
end Erdos137.Price
#print axioms Erdos137.Price.low_of_together
