import PriceSpan
import PriceOverlap

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {H U : ℝ}
  {β : Type} [Finite β] (N : ℕ) (σ : ℕ → Jets.Slot p K) (m : ℕ → ℕ)
  (D : ℕ → Band) (R Z W : ℕ → Form (b.alphabet K) β)
  (x y : ℕ → 𝓞 K) (d : ℕ → ℝ)
  (A : BProbe L I (fun _ => β → b.alphabet K))

def generators (U : ℝ) (i : ℕ) : Set (Form (b.alphabet K) β) :=
  {z | (tap U : BProbe L I (fun _ => b.alphabet K)).pull (fun _ => z.toAddMonoidHom) ≤ A ∨
    ∃ j < i, σ j = σ i ∧ m i ≤ m j ∧ D j = D i ∧ R j = z}

theorem span_covered (hu : 0 ≤ U) (hs : ∀ i < N, (σ i).1 ≤ b.shifts)
    (hj : ∀ i < N, 2*m i ≤ b.n) (hb : ∀ i < N, (D i).hi * U ≤ b.energy)
    (hw : ∀ i < N, W i ∈ Submodule.span (b.alphabet K) (generators I σ m D R A U i))
    (i : ℕ) (hi : i < N) :
    (T.jet I (σ i) (m i) (Strip.rect b (D i) U)).pull (literalRow T (W i).toAddMonoidHom) ≤
      slabJets T I (range i) σ m D (fun j => (R j).toAddMonoidHom) U ⊔ A := by
  refine (pull_pull (T.jet I (σ i) (m i) (Strip.rect b (D i) U)) T.lit
    (fun _ => (W i).toAddMonoidHom)).symm.trans_le ?_
  refine span_read T I (hs i hi) _ _ ?_ _ (hw i hi)
  intro z hz
  rcases hz with h | ⟨j,hj',he,hk,hd,rfl⟩
  · refine ⟨m i,le_rfl,hj i hi,?_⟩
    rw [pull_pull]
    exact (covered_literal T I z.toAddMonoidHom (σ i) (m i)
      (Strip.rect_flat hu (hb i hi)).ceil hu).trans (h.trans le_sup_right)
  · refine ⟨m j,hk,hj j (hj'.trans hi),?_⟩
    rw [← he,← hd]
    exact le_sup_of_le_left (Finset.le_sup (f:=fun a =>
      ((T.jet I (σ a) (m a) (Strip.rect b (D a) U)).pull T.lit).pull
        (fun _ => (R a).toAddMonoidHom)) (mem_range.mpr hj'))

set_option maxHeartbeats 700000 in
theorem flag_gain {e l : ℕ} (n : ℕ) (hn : n ≠ 0) (hu : 0 ≤ U) (hU : U ≤ H)
    (hd : ∀ i < N, 0 ≤ d i ∧ d i ≤ U)
    (hs : ∀ i < N, (σ i).1 ≤ b.shifts) (hj : ∀ i < N, 2*m i ≤ b.n)
    (hm : ∀ i < N, 0 < m i) (hb : ∀ i < N, (D i).hi * H ≤ b.energy)
    (hx : ∀ i < N, (x i:K) ≠ 0) (hy : ∀ i < N, (y i:K) ≠ 0)
    (hh : ∀ i < N, m i * P.w (σ i) (P.of (y i)) ≤ (D i).lo * (U - d i))
    (hz : ∀ i < N, (tap (d i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (Z i).toAddMonoidHom) ≤ A)
    (hw : ∀ i < N, W i ∈ Submodule.span (b.alphabet K) (generators I σ m D R A U i))
    (he : ∀ i < N, ∀ t, modO _ (x i) * R i t = modO _ (y i) * Z i t + W i t)
    (hg : ∀ i < N, m i * (natDepth p n / (p.val:ℝ)^(σ i).1) ≤ (D i).lo * (H-U))
    (hl : ∀ i < N, (D i).hi * U ≤ e * threshold p (σ i).1)
    (hL : ∀ i < N, e*m i ≤ l) (hprec : l ≤ b.n) :
    let J := slabJets T I (range N) σ m D (fun i => (R i).toAddMonoidHom)
    ∃ Q : BProbe L I (fun _ => β → ModO K (p.val ^ l)), Q.Ceil U ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow p.val hprec)) ≤ (J H).pull (scaleTuple n) ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow p.val hprec)) ≤ A ∧
      (J U).cap - ∑ i ∈ range N, pivotBill σ m D x y d U i ≤ Q.cap := by
  intro J
  have hb' (i) (hi : i < N) : (D i).hi * U ≤ b.energy :=
    (mul_le_mul_of_nonneg_left hU (D i).hi_pos.le).trans (hb i hi)
  have hW := span_covered T I N σ m D R W A hu hs hj hb' hw
  have hd' := slab_defect T I N σ m D (fun i => (R i).toAddMonoidHom)
    (fun i => (Z i).toAddMonoidHom) (fun i => (W i).toAddMonoidHom) x y d A
    hu hd hs hj hm hb' hx hy hh hz hW he
  obtain ⟨Q,hq,hj',ha,hcap⟩ := fixed_overlap T I (range N) σ m D
    (fun i => (R i).toAddMonoidHom) n hn hu hU
    (fun i h => hs i (mem_range.mp h)) (fun i h => hj i (mem_range.mp h))
    (fun i h => hm i (mem_range.mp h)) (fun i h => hb i (mem_range.mp h))
    (fun i h => hg i (mem_range.mp h)) (fun i h => hl i (mem_range.mp h))
    (fun i h => hL i (mem_range.mp h)) hprec A
  exact ⟨Q,hq,hj',ha,(sub_le_sub_left hd' _).trans_eq hcap.symm⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.span_covered
#print axioms Erdos137.Price.flag_gain
