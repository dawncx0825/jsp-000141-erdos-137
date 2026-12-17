import PriceFine

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Type} [Field E] [NumberField E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {A β : Type} [Fintype A] [Fintype β]
  (V : A → Actual E) (d : ℕ) (X : ℝ)
  (R : A → Form (b.alphabet E) β)
  {γ : Type} (t : ℝ)
  (F : Finset γ) (C : γ → β → 𝓞 E) (δ : γ → ℝ)
  {U H : ℝ} {l : ℕ}

set_option maxHeartbeats 800000 in
theorem improve_gain (n : ℕ) (hl : l ≤ b.n)
    (h0 : 0 ≤ U) (hH : U ≤ H)
    (hr : Function.Surjective (AddMonoidHom.pi (fun i => (R i).toAddMonoidHom)))
    (W : Band) (hW : W.hi ≤ v.resPrime.val * W.lo) (hw : W.hi * H ≤ b.energy)
    {mass ε gain : ℝ} (hm : 0 ≤ mass) (hε : 0 < ε)
    (hq : ∀ D ≤ W, ∃ q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)),
      q.Ceil U ∧ q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        (actualRegister v T I V d X t R D H).pull (scaleTuple n) ∧
      q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        tapRows I (v.resPrime.val ^ b.n) F C δ ∧ D.width * (gain + D.lo * mass) ≤ q.cap) :
    ∃ q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)),
      q.Ceil U ∧ q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        (actualRegister v T I V d X t R W H).pull (scaleTuple n) ∧
      q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        tapRows I (v.resPrime.val ^ b.n) F C δ ∧ W.width * (gain - ε) + W.len * mass ≤ q.cap := by
  obtain ⟨S,D,hs,hd,hfine⟩ := fine_bands W hε hm gain
  have hb (i) (hi : i ∈ S) := (mul_le_mul_of_nonneg_right
    (Band.le_iff.mp (hs i hi)).2 (h0.trans hH)).trans hw
  choose! q hq' using (fun i hi => hq _ (hs i hi))
  let g (i : ℕ) := Strip.rect b (D i) H
  have hp := h0.trans hH
  have hf (i) (hi : i ∈ S) : (g i).Flat (D i) H := Strip.rect_flat hp (hb i hi)
  have sep : (S : Set ℕ).Pairwise fun i j => Disjoint (g i) (g j) :=
    fun i hi j hj h => (hf i hi).onBand.disjoint (hf j hj).onBand (hd hi hj h)
  have on (i) (hi : i ∈ S) := (hf i hi).onBand.mono (hs i hi)
  have whole : (S.sup g).Simple := by
    have h : S.sup g ≤ Strip.rect b W H :=
      Finset.sup_le fun i hi => (Strip.le_rect hp).mpr ⟨on i hi,(hf i hi).ceil⟩
    exact ((Strip.le_rect hp).mp h).1.simple hW
  let f := FlagOverlap.lower (K:=E) (α:=β) (ι:=ι) (pow_dvd_pow v.resPrime.val hl)
  have fs : ∀ᶠ i in u, Function.Surjective (f i) := FlagOverlap.surj_lower _ _
  have add : (S.sup q).cap = ∑ i ∈ S, (q i).cap := by
    rw [← cap_pull f _ fs,pull_finset_sup]
    refine (sum_under_master T I g _ hr sep whole (fun i hi => (on i hi).simple hW) n _
      (fun i hi => (hq' i hi).2.1.trans (pull_mono _ (actualRegister_le v T I V d X R _ _ _)))).trans ?_
    exact sum_congr rfl fun i _ => cap_pull _ _ fs
  refine ⟨S.sup q,ceil_finset_sup h0 fun i hi => (hq' i hi).1,?_,?_,?_⟩
  · rw [pull_finset_sup]
    refine Finset.sup_le fun i hi => (hq' i hi).2.1.trans ?_
    have hh : g i ≤ Strip.rect b W H :=
      (Strip.le_rect hp).mpr ⟨on i hi,(hf i hi).ceil⟩
    exact pull_mono _ (pull_mono _ (Finset.sup_mono_fun fun _ _ =>
      pull_mono _ (pull_mono _ (Finset.sup_mono_fun fun _ _ => T.jet_mono I _ _ hh))))
  · rw [pull_finset_sup]
    exact Finset.sup_le fun i hi => (hq' i hi).2.2.1
  rw [add]
  exact hfine.trans (sum_le_sum fun i hi => (hq' i hi).2.2.2)
end
end Erdos137.Price
#print axioms Erdos137.Price.improve_gain
