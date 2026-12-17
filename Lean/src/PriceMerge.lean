import PriceSum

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
  {α γ : Type} (S : Finset α) (D : α → Band) (t : α → ℝ)
  (F : Finset γ) (C : γ → β → 𝓞 E) (δ : γ → ℝ)
  {U H : ℝ} {l : ℕ}

theorem actualRegister_le (t : ℝ) (D : Band) (H : ℝ) :
    actualRegister v T I V d X t R D H ≤
      master T I (fun i => (R i).toAddMonoidHom) (Strip.rect b D H) := by
  rw [actualRegister,register,pull_finset_sup,master]
  refine Finset.sup_mono_fun fun i _ => ?_
  rw [pull_pull]
  exact pull_mono (fun _ => (R i).toAddMonoidHom)
    (pull_mono T.lit (assembled_le T I _ _ _ _))

set_option maxHeartbeats 800000 in
theorem merge_gain [IsGalois ℚ E] (n : ℕ) [NeZero n] (cost : α → ℝ) (hl : l ≤ b.n)
    (h0 : 0 ≤ U) (hH : U ≤ H)
    (hr : Function.Surjective (AddMonoidHom.pi (fun i => (R i).toAddMonoidHom)))
    (W : Band) (hW : W.hi ≤ v.resPrime.val * W.lo)
    (hd : (S : Set α).Pairwise fun i j => Disjoint (↑(D i) : Set ℝ) (D j))
    (hs : ∀ i ∈ S, D i ≤ W) (hb : ∀ i ∈ S, (D i).hi * H ≤ b.energy)
    (hδ : ∀ j ∈ F, 0 ≤ δ j ∧ δ j ≤ U)
    (hq : ∀ i ∈ S, ∃ q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)),
      q.Ceil U ∧ q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        (actualRegister v T I V d X (t i) R (D i) H).pull (scaleTuple n) ∧
      q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hl)) ≤
        tapRows I (v.resPrime.val ^ b.n) F C δ ∧ cost i ≤ q.cap) :
    let Pre := (tap H : BProbe L I (fun _ => β → ModO E n)).pull
      (FlagOverlap.lower (dvd_mul_right n (v.resPrime.val ^ b.n)))
    ∃ Q : BProbe L I (fun _ => β → ModO E (n * v.resPrime.val ^ b.n)),
      Pre ≤ Q ∧ Q.Ceil H ∧
      Q ≤ Pre ⊔ tapRows I (n * v.resPrime.val ^ b.n) F C δ ∧
      Q ≤ Pre ⊔ (S.sup (fun i => actualRegister v T I V d X (t i) R (D i) H)).pull
        (FlagOverlap.lower (dvd_mul_left (v.resPrime.val^b.n) n)) ∧
      Q ≤ Pre ⊔ (tap U : BProbe L I (fun _ => β → ModO E (n*v.resPrime.val^l))).pull
        (FlagOverlap.lower (Nat.mul_dvd_mul_left n (pow_dvd_pow v.resPrime.val hl))) ∧
      ∑ i ∈ S, cost i ≤ Q.cap - Pre.cap := by
  intro Pre
  choose! q hq' using hq
  let g (i : α) := Strip.rect b (D i) H
  let J (i : α) := actualRegister v T I V d X (t i) R (D i) H
  have hp := h0.trans hH
  have hf (i) (hi : i ∈ S) : (g i).Flat (D i) H := Strip.rect_flat hp (hb i hi)
  have sep : (S : Set α).Pairwise fun i j => Disjoint (g i) (g j) :=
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
  have hJ : (S.sup J).Ceil H := ceil_finset_sup hp fun i hi =>
    actualRegister_ceil v T I V d X (t i) R hp (hb i hi)
  have hB := (tapRows_ceil (L:=L) I (n*v.resPrime.val^b.n) F C δ h0 hδ).mono hH
  have hq₀ : (S.sup q).Ceil U := ceil_finset_sup h0 fun i hi => (hq' i hi).1
  have hq₁ : (S.sup q).pull f ≤ (S.sup J).pull (scaleTuple n) := by
    rw [pull_finset_sup,pull_finset_sup]
    exact Finset.sup_mono_fun fun i hi => (hq' i hi).2.1
  have hq₂ : (S.sup q).pull f ≤
      (tapRows I (n*v.resPrime.val^b.n) F C δ).pull (shiftIn n (v.resPrime.val^b.n)) := by
    rw [pull_finset_sup,tapRows_shiftIn I n _ F C δ (fun i hi => (hδ i hi).1)]
    exact Finset.sup_le fun i hi => (hq' i hi).2.2.1
  obtain ⟨Q,h₀,h₁,hcap,h₂,h₃,h₄⟩ := restore n hl _ _ (S.sup q) h0 hH hJ hB hq₀ hq₁ hq₂
  refine ⟨Q,h₀,h₁,h₂,h₃,h₄,?_⟩
  rw [hcap,add_sub_cancel_left,add]
  exact sum_le_sum fun i hi => (hq' i hi).2.2.2

end
end Erdos137.Price
#print axioms Erdos137.Price.merge_gain
