import PriceFlag
import PriceRegister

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
  {A β : Type} [Fintype A] [Finite β] (V : A → Actual E) (d : ℕ) (X t : ℝ)
  (R : A → Form (b.alphabet E) β)
  (N : ℕ) (a : ℕ → A) (k : ℕ → Branch E d)
  (Z W : ℕ → Form (b.alphabet E) β)
  (x y : ℕ → 𝓞 E) (depth : ℕ → ℝ)
  (B : BProbe L I (fun _ => β → b.alphabet E))

def weight (i : ℕ) := marks v d X t (V (a i)) (k i)

def slotFee (i : ℕ) :=
  Scalar.price (slotMap v (k i).2 ((y i:E) / x i)) / (v.resPrime.val:ℝ)^(k i).1.val

set_option maxHeartbeats 900000 in
include hm hg hu in
theorem net_gain {e l : ℕ} (n : ℕ) (hn : n ≠ 0) (h0 : 0 ≤ U) (hU : U ≤ H)
    (h : Enumeration v V d X t N a k)
    (hr : Function.Surjective (AddMonoidHom.pi (fun i => (R i).toAddMonoidHom)))
    (hs : d ≤ b.shifts) (hD : D.hi ≤ v.resPrime.val*D.lo)
    (hj : ∀ i c, 2*marks v d X t (V i) c ≤ b.n)
    (hch : ∀ i, chargeAt hζ X (V i) v d t ≤ D.lo * U)
    (hd : ∀ i < N, 0 ≤ depth i ∧ depth i ≤ U) (hb : D.hi * H ≤ b.energy)
    (hx : ∀ i < N, (x i:E) ≠ 0) (hy : ∀ i < N, (y i:E) ≠ 0)
    (hh : ∀ i < N, weight v V d X t a k i * P.w (realSlot v (k i)) (P.of (y i)) ≤
      D.lo * (U - depth i))
    (hz : ∀ i < N, (tap (depth i) : BProbe L I (fun _ => b.alphabet E)).pull
      (fun _ => (Z i).toAddMonoidHom) ≤ B)
    (hw : ∀ i < N, W i ∈ Submodule.span (b.alphabet E)
      (generators I (fun i => realSlot v (k i)) (weight v V d X t a k) (fun _ => D)
        (fun i => R (a i)) B U i))
    (he : ∀ i < N, ∀ z, modO _ (x i) * R (a i) z = modO _ (y i) * Z i z + W i z)
    (hgap : ∀ i < N, weight v V d X t a k i *
      (natDepth v.resPrime n / (v.resPrime.val:ℝ)^(k i).1.val) ≤ D.lo * (H-U))
    (hl : ∀ i < N, D.hi * U ≤ e * threshold v.resPrime (k i).1.val)
    (hL : ∀ i < N, e * weight v V d X t a k i ≤ l) (hprec : l ≤ b.n) :
    ∃ Q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)), Q.Ceil U ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hprec)) ≤
        ((register v T I (Strip.rect b D H) d X t V).pull
          (fun _ => AddMonoidHom.pi (fun i => (R i).toAddMonoidHom))).pull (scaleTuple n) ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hprec)) ≤ B ∧
      (∑ i ∈ range N, (weight v V d X t a k i : ℝ) *
        (D.len*depth i + D.width*slotFee v d k x y i)) -
        D.width * ∑ i, chargeAt hζ X (V i) v d t ≤ Q.cap := by
  let σ := fun i => realSlot v (k i)
  let m := weight v V d X t a k
  have hs' (i) (_ : i < N) : (σ i).1 ≤ b.shifts := (Nat.le_of_lt_succ (k i).1.isLt).trans hs
  have hj' (i) (_ : i < N) : 2*m i ≤ b.n := hj (a i) (k i)
  obtain ⟨Q,hq,hj'',ha,hcap⟩ := flag_gain T I N σ m (fun _ => D)
    (fun i => R (a i)) Z W x y depth B n hn h0 hU hd hs' hj' h.pos
    (fun _ _ => hb) hx hy hh hz hw he hgap hl hL hprec
  let F := fun i => (R i).toAddMonoidHom
  have hf := Strip.rect_flat h0 ((mul_le_mul_of_nonneg_left hU D.hi_pos.le).trans hb)
  have high (i) : (Strip.rect b D U).High D (chargeAt hζ X (V i) v d t) := by
    refine ⟨hf.onBand,fun r hr' => ?_⟩
    rw [hf.of_mem hr']
    exact (hch i).trans (mul_le_mul_of_nonneg_right hr'.1 h0)
  have hh' := listed_cap hζ hm hg hu v T I V d X t F N a k h hr hs (hf.onBand.simple hD)
    hj high hf
  refine ⟨Q,hq,?_,ha,le_trans (le_of_eq ?_) hcap⟩
  · rw [← assembled_register v T I V d X t F N a k h D H]
    exact hj''
  · dsimp only [F,m,weight,σ] at hh' ⊢
    erw [hh',sub_right_comm,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold pivotBill slotFee realSlot weight
    ring

end
end Erdos137.Price
#print axioms Erdos137.Price.net_gain
