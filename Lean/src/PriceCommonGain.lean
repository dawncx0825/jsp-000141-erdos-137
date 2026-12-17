import PriceNet
import PriceReturn
import PriceTapRows

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector) {D : Band} {U H : ℝ}
  {A β : Type} [Fintype A] [Fintype β] (V : A → Actual E) (d : ℕ) (X t : ℝ)
  (R : A → Form (b.alphabet E) β)
  (N : ℕ) (a : ℕ → A) (k : ℕ → Branch E d)
  (W : ℕ → Form (b.alphabet E) β)
  (x y : ℕ → 𝓞 E)
  {α : Type} (S : Finset α) (C : α → β → 𝓞 E) (δ : α → ℝ) (z : ℕ → α)

def priorRows (U : ℝ) (i : ℕ) : Set (Form (b.alphabet E) β) :=
  {w | (∃ j ∈ S, δ j = U ∧ modForm _ (C j) = w) ∨
    ∃ j < i, k j = k i ∧ weight v V d X t a k i ≤ weight v V d X t a k j ∧ R (a j) = w}

def actualRegister (D : Band) (H : ℝ) :=
  (register v T I (Strip.rect b D H) d X t V).pull
    (fun _ => AddMonoidHom.pi (fun i => (R i).toAddMonoidHom))

theorem actualRegister_ceil (hH : 0 ≤ H) (hb : D.hi * H ≤ b.energy) :
    (actualRegister v T I V d X t R D H).Ceil H := by
  have hf := Strip.rect_flat hH hb
  refine Ceil.pull ?_ hH _
  refine ceil_finset_sup hH fun i _ => Ceil.pull ?_ hH _
  exact ((T.ceil_F I _ hf.ceil).of_le (assembled_le T I _ _ _ _)).pull hH _

set_option maxHeartbeats 1000000 in
include hm hg hu in
theorem common_gain {e l : ℕ} (n : ℕ) [NeZero n] (h0 : 0 ≤ U) (hU : U ≤ H)
    (h : Enumeration v V d X t N a k)
    (hr : Function.Surjective (AddMonoidHom.pi (fun i => (R i).toAddMonoidHom)))
    (hs : d ≤ b.shifts) (hD : D.hi ≤ v.resPrime.val*D.lo)
    (hj : ∀ i c, 2*marks v d X t (V i) c ≤ b.n)
    (hch : ∀ i, chargeAt hζ X (V i) v d t ≤ D.lo * U)
    (hd : ∀ j ∈ S, 0 ≤ δ j ∧ δ j ≤ U) (hb : D.hi * H ≤ b.energy)
    (hx : ∀ i < N, (x i:E) ≠ 0) (hy : ∀ i < N, (y i:E) ≠ 0)
    (hh : ∀ i < N, weight v V d X t a k i * P.w (realSlot v (k i)) (P.of (y i)) ≤
      D.lo * (U - δ (z i)))
    (hz : ∀ i < N, z i ∈ S)
    (hw : ∀ i < N, W i ∈ Submodule.span (b.alphabet E)
      (priorRows v V d X t R a k S C δ U i))
    (he : ∀ i < N, ∀ r, modO _ (x i) * R (a i) r =
      modO _ (y i) * modForm _ (C (z i)) r + W i r)
    (hgap : ∀ i < N, weight v V d X t a k i *
      (natDepth v.resPrime n / (v.resPrime.val:ℝ)^(k i).1.val) ≤ D.lo * (H-U))
    (hl : ∀ i < N, D.hi * U ≤ e * threshold v.resPrime (k i).1.val)
    (hL : ∀ i < N, e * weight v V d X t a k i ≤ l) (hprec : l ≤ b.n) :
    let F := (tap H : BProbe L I (fun _ => β → ModO E n)).pull
      (FlagOverlap.lower (dvd_mul_right n (v.resPrime.val ^ b.n)))
    ∃ Q : BProbe L I (fun _ => β → ModO E (n * v.resPrime.val ^ b.n)),
      F ≤ Q ∧ Q.Ceil H ∧
      Q ≤ F ⊔ tapRows I (n * v.resPrime.val ^ b.n) S C δ ∧
      Q ≤ F ⊔ (actualRegister v T I V d X t R D H).pull
        (FlagOverlap.lower (dvd_mul_left (v.resPrime.val^b.n) n)) ∧
      Q ≤ F ⊔ (tap U : BProbe L I (fun _ => β → ModO E (n*v.resPrime.val^l))).pull
        (FlagOverlap.lower (Nat.mul_dvd_mul_left n (pow_dvd_pow v.resPrime.val hprec))) ∧
      (∑ i ∈ range N, (weight v V d X t a k i : ℝ) *
        (D.len*δ (z i) + D.width*slotFee v d k x y i)) -
        D.width * ∑ i, chargeAt hζ X (V i) v d t ≤ Q.cap - F.cap := by
  intro F
  let m := v.resPrime.val^b.n
  letI : NeZero m := ⟨pow_ne_zero _ v.resPrime.prop.ne_zero⟩
  let B := tapRows (L:=L) I m S C δ
  have ht (j) (hj : j ∈ S) :
      (tap (δ j) : BProbe L I (fun _ => ModO E m)).pull
        (fun _ => (modForm m (C j)).toAddMonoidHom) ≤ B :=
    Finset.le_sup (f:=fun j => (tap (δ j) : BProbe L I (fun _ => ModO E m)).pull
      (fun _ => (modForm m (C j)).toAddMonoidHom)) hj
  have hw' (i) (hi : i < N) : W i ∈ Submodule.span (b.alphabet E)
      (generators I (fun i => realSlot v (k i)) (weight v V d X t a k)
        (fun _ => D) (fun i => R (a i)) B U i) := by
    refine Submodule.span_mono ?_ (hw i hi)
    intro w hw
    rcases hw with ⟨j,hj,he,rfl⟩ | ⟨j,hj,hk,hm,rfl⟩
    · exact Or.inl (he ▸ ht j hj)
    · exact Or.inr ⟨j,hj,congrArg (realSlot v) hk,hm,rfl,rfl⟩
  obtain ⟨q,hq,hj',ha,hcap⟩ := net_gain hζ hm hg hu v T I V d X t R N a k
    (fun i => modForm m (C (z i))) W x y (fun i => δ (z i)) B n (NeZero.ne n)
    h0 hU h hr hs hD hj hch (fun i hi => hd _ (hz i hi)) hb hx hy hh
    (fun i hi => ht _ (hz i hi)) hw' he hgap hl hL hprec
  have hfl := tapRows_ceil (L:=L) I (n*m) S C δ h0 hd
  have hreg := actualRegister_ceil v T I V d X t R (h0.trans hU) hb
  obtain ⟨Q,hF,hQ,hcap',h1,h2,h3⟩ := restore n hprec _ _ q h0 hU hreg
    (hfl.mono hU) hq hj' (by
      rw [tapRows_shiftIn I n m S C δ (fun i hi => (hd i hi).1)]
      exact ha)
  exact ⟨Q,hF,hQ,h1,h2,h3,hcap.trans_eq (by rw [hcap',add_sub_cancel_left])⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.common_gain
