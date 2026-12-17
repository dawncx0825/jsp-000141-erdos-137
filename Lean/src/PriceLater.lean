import PriceShift

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g f h : Strip b} {D : Band}
  {β : Type} [Finite β]

theorem delayed_literal (r z w e : (β → b.alphabet K) →+ b.alphabet K)
    (B : BProbe L I (fun _ => β → b.alphabet K))
    (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    {x y : 𝓞 K} (hx : (x:K) ≠ 0) (hy : (y:K) ≠ 0)
    (hg : g.On D) (hh : h.High D (j * P.w s (P.of y))) (hle : h ≤ g)
    (hf : f ≤ h.tilt (j * P.w s (P.of y)))
    (hz : (T.jet I s j f).pull (literalRow T z) ≤ B)
    (hw : (T.jet I s j h).pull (literalRow T w) ≤ B)
    (he : (T.jet I s j g).pull (literalRow T e) ≤ B)
    (heq : ∀ t, modO _ x * r t = modO _ y * z t + w t + e t) :
    ((T.jet I s j g).pull (literalRow T r)).defect B ≤
      j * (g.area - f.area) - D.width * (j * (Scalar.price (s.2 ((y:K) / x)) / (p.val:ℝ)^s.1)) := by
  have ha : P.ev s (P.of x) ≠ 0 := by rw [P.ev_of]; exact (map_ne_zero s.2).mpr hx
  have hc : P.ev s (P.of y) ≠ 0 := by rw [P.ev_of]; exact (map_ne_zero s.2).mpr hy
  refine (delayed_pivot T I (literalRow T r) (literalRow T z)
    (literalRow T w) (literalRow T e) B hs hj hm ha hc hg hh hle hf hz hw he ?_).trans_eq ?_
  · filter_upwards [T.compatible x,T.compatible y] with i h k t
    rw [h,k]
    change T.literal i _ * T.literal i (r t) =
      T.literal i _ * T.literal i (z t) + T.literal i (w t) + T.literal i (e t)
    rw [← map_mul,heq,map_add,map_add,map_mul]
  · rw [ratio_fee P s hx hy]
    ring

variable {U : ℝ} (N : ℕ) (σ : ℕ → Jets.Slot p K) (m : ℕ → ℕ)
  (D : ℕ → Band) (R Z W E : ℕ → (β → b.alphabet K) →+ b.alphabet K)
  (x y : ℕ → 𝓞 K) (d v : ℕ → ℝ)

set_option maxHeartbeats 700000 in
theorem delayed_slab (A : BProbe L I (fun _ => β → b.alphabet K))
    (hu : 0 ≤ U) (hd : ∀ i < N, 0 ≤ d i ∧ d i ≤ v i ∧ v i ≤ U)
    (hs : ∀ i < N, (σ i).1 ≤ b.shifts) (hj : ∀ i < N, 2*m i ≤ b.n)
    (hm : ∀ i < N, 0 < m i) (hb : ∀ i < N, (D i).hi * U ≤ b.energy)
    (hx : ∀ i < N, (x i:K) ≠ 0) (hy : ∀ i < N, (y i:K) ≠ 0)
    (hh : ∀ i < N, m i * P.w (σ i) (P.of (y i)) ≤ (D i).lo * (v i - d i))
    (hz : ∀ i < N, (tap (d i) : BProbe L I (fun _ => b.alphabet K)).pull (fun _ => Z i) ≤ A)
    (hw : ∀ i < N, (tap (v i) : BProbe L I (fun _ => b.alphabet K)).pull (fun _ => W i) ≤ A)
    (he : ∀ i < N, (T.jet I (σ i) (m i) (Strip.rect b (D i) U)).pull
      (literalRow T (E i)) ≤ slabJets T I (range i) σ m D R U ⊔ A)
    (heq : ∀ i < N, ∀ t, modO _ (x i) * R i t = modO _ (y i) * Z i t + W i t + E i t) :
    (slabJets T I (range N) σ m D R U).defect A ≤
      ∑ i ∈ range N, pivotBill σ m D x y d U i := by
  rw [slab_summands]
  refine ordered_defects I A _ _ _ fun i hi => ?_
  rw [← slab_summands T I i σ m D R U]
  obtain ⟨hd0,hd1,hd2⟩ := hd i hi
  have hv := hd0.trans hd1
  have hg := Strip.rect_flat hu (hb i hi)
  have hv' := Strip.rect_flat hv
    ((mul_le_mul_of_nonneg_left hd2 (D i).hi_pos.le).trans (hb i hi))
  have hf := Strip.rect_flat hd0
    ((mul_le_mul_of_nonneg_left (hd1.trans hd2) (D i).hi_pos.le).trans (hb i hi))
  have hp := hh i hi
  have ht := flat_tilt hf hv' (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)) hp
  have high : (Strip.rect b (D i) (v i)).High (D i) (m i * P.w (σ i) (P.of (y i))) := by
    refine ⟨hv'.onBand,fun r hr => ?_⟩
    rw [hv'.of_mem hr]
    exact hp.trans (mul_le_mul hr.1 (sub_le_self _ hd0) (sub_nonneg.mpr hd1)
      ((D i).mem_pos hr).le)
  have hle : Strip.rect b (D i) (v i) ≤ Strip.rect b (D i) U :=
    (Strip.le_rect hu).mpr ⟨hv'.onBand,fun r hr => (hv'.ceil r hr).trans hd2⟩
  have hz' := (covered_literal T I (Z i) (σ i) (m i) hf.ceil hd0).trans (hz i hi)
  have hw' := (covered_literal T I (W i) (σ i) (m i) hv'.ceil hv).trans (hw i hi)
  refine (delayed_literal T I (R i) (Z i) (W i) (E i) _ (hs i hi) (hj i hi) (hm i hi)
    (hx i hi) (hy i hi) hg.onBand high hle ht (hz'.trans le_sup_right)
    (hw'.trans le_sup_right) (he i hi) (heq i hi)).trans_eq ?_
  rw [pivotBill,hg.area,hf.area,mul_sub (D i).len]

end
end Erdos137.Price
#print axioms Erdos137.Price.delayed_slab
