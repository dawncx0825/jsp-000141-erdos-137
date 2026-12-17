import PriceCapacity
import PriceDescent
import ScalarPrices

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g f : Strip b} {D : Band}
  {a c : P.R}

theorem jet_high_cap (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    (ha : P.ev s a ≠ 0) (hg : g.High D (j * P.w s a)) :
    (T.C.star a (T.jet I s j g)).cap = j * g.area - D.width * (j * P.w s a) := by
  have hp : pairs P {()} (fun _ => s) (fun _ => j) = 0 := by
    simp [pairs,interaction,Prism.w]
  have ht : toll P {()} (fun _ => s) (fun _ => j) a = j * P.w s a := by simp [toll]
  simpa only [assembled,Finset.sup_singleton,hp,ht,massOrder,sum_singleton,zero_add] using
    assembled_star_cap T I (S:={()}) (σ:=fun _ => s) (m:=fun _ => j)
      (fun _ _ => hs) (fun _ _ => hj) (fun _ _ => hm) (fun _ _ _ _ _ => Subsingleton.elim _ _)
      (a:=a) (fun _ _ => ha) (D:=D) (g:=g) (by rw [hp,ht,zero_add]; exact hg)

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
  (r z : ∀ i, Y i →+ T.X i) (A : BProbe L I Y)

theorem pivot_defect (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    (ha : P.ev s a ≠ 0) (hc : P.ev s c ≠ 0)
    (hg : g.High D (j * P.w s c)) (hf : f ≤ g.tilt (j * P.w s c))
    (hz : (T.jet I s j f).pull z ≤ A)
    (hr : (T.C.star a (T.jet I s j g)).pull r ≤ (T.C.star c (T.jet I s j g)).pull z ⊔ A) :
    ((T.jet I s j g).pull r).defect A ≤
      j * (g.area - f.area) + D.width * (j * (P.w s a - P.w s c)) := by
  let Q := T.jet I s j g
  let C := T.C.star c Q
  let Z := T.jet I s j f
  have h₁ : (Q.pull r).defect ((T.C.star a Q).pull r) ≤ D.width * (j * P.w s a) := by
    refine (defect_pull_le ..).trans ?_
    rw [defect_of_ge (T.C.star_le (T.stable_jet I s j g) a)]
    exact jet_loss_le T I hs hj ha hg.1
  have h₂ : Z ≤ C := (T.jet_mono I s j hf).trans (jet_tilt_le T I hs hj hm hc g)
  have h₃ : ((T.C.star a Q).pull r).defect A ≤ C.cap - Z.cap := by
    refine (defect_mono hr (le_refl A)).trans ?_
    rw [defect,sup_assoc,sup_idem,← defect]
    exact (defect_mono le_rfl hz).trans ((defect_pull_le ..).trans_eq (defect_of_ge h₂))
  refine (defect_triangle _ _ _).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold C Q Z
  rw [jet_high_cap T I hs hj hm hc hg,jet_cap T I hs hj]
  ring

theorem pivot_equation (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    (ha : P.ev s a ≠ 0) (hc : P.ev s c ≠ 0)
    (hg : g.High D (j * P.w s c)) (hf : f ≤ g.tilt (j * P.w s c))
    (hz : (T.jet I s j f).pull z ≤ A)
    (w : ∀ i, Y i →+ T.X i) (hw : (T.jet I s j g).pull w ≤ A)
    (he : ∀ᶠ i in u, ∀ x, T.C.rep a i * r i x = T.C.rep c i * z i x + w i x) :
    ((T.jet I s j g).pull r).defect A ≤
      j * (g.area - f.area) + D.width * (j * (P.w s a - P.w s c)) := by
  refine pivot_defect T I r z A hs hj hm ha hc hg hf hz ?_
  rw [Coeff.star,Coeff.star,pull_pull,pull_pull]
  let k := fun i => (T.C.act c i).comp (z i)
  refine (pull_congr _ (g:=k+w) he).trans_le ((pull_add_le (T.jet I s j g) k w).trans (sup_le_sup le_rfl hw))

theorem ordered_defects (Q : ℕ → BProbe L I Y) (c : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, (Q i).defect ((Finset.range i).sup Q ⊔ A) ≤ c i) :
    ((Finset.range n).sup Q).defect A ≤ ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp [defect]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.range_add_one,Finset.sup_insert]
    have h' := add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
    refine le_trans (le_of_eq ?_) h'
    simp only [defect,sup_assoc]
    ring

theorem ratio_fee (P : Prism p K) (s : Jets.Slot p K) {x y : 𝓞 K} (hx : (x:K) ≠ 0)
    (hy : (y:K) ≠ 0) :
    P.w s (P.of x) - P.w s (P.of y) = -Scalar.price (s.2 ((y:K) / x)) / (p.val:ℝ)^s.1 := by
  rw [Prism.w,Prism.w,P.ev_of,P.ev_of,Scalar.price,map_div₀,norm_div,
    Real.log_div (norm_ne_zero_iff.mpr ((map_ne_zero s.2).mpr hy))
      (norm_ne_zero_iff.mpr ((map_ne_zero s.2).mpr hx))]
  ring

variable {β : Type} [Finite β]

def literalRow (r : (β → b.alphabet K) →+ b.alphabet K) (i : ι) :=
  (T.lit i).comp r

theorem pivot_literal (r z w : (β → b.alphabet K) →+ b.alphabet K)
    (B : BProbe L I (fun _ => β → b.alphabet K))
    (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hm : 0 < j)
    {x y : 𝓞 K} (hx : (x:K) ≠ 0) (hy : (y:K) ≠ 0)
    (hg : g.High D (j * P.w s (P.of y))) (hf : f ≤ g.tilt (j * P.w s (P.of y)))
    (hz : (T.jet I s j f).pull (literalRow T z) ≤ B)
    (hw : (T.jet I s j g).pull (literalRow T w) ≤ B)
    (he : ∀ t, modO _ x * r t = modO _ y * z t + w t) :
    ((T.jet I s j g).pull (literalRow T r)).defect B ≤
      j * (g.area - f.area) - D.width * (j * (Scalar.price (s.2 ((y:K) / x)) / (p.val:ℝ)^s.1)) := by
  have ha : P.ev s (P.of x) ≠ 0 := by rw [P.ev_of]; exact (map_ne_zero s.2).mpr hx
  have hc : P.ev s (P.of y) ≠ 0 := by rw [P.ev_of]; exact (map_ne_zero s.2).mpr hy
  refine (pivot_equation T I (literalRow T r) (literalRow T z) B hs hj hm ha hc hg hf hz
    (literalRow T w) hw ?_).trans_eq ?_
  · filter_upwards [T.compatible x,T.compatible y] with i h k t
    rw [h,k]
    change T.literal i _ * T.literal i (r t) = T.literal i _ * T.literal i (z t) + T.literal i (w t)
    rw [← map_mul,he,map_add,map_mul]
  · rw [ratio_fee P s hx hy]
    ring

end
end Erdos137.Price
#print axioms Erdos137.Price.pivot_defect
#print axioms Erdos137.Price.pivot_literal



namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {e l : ℕ} {H U : ℝ}
  {α β : Type} [Finite β] (S : Finset α) (σ : α → Jets.Slot p K) (m : α → ℕ)
  (D : α → Band) (R : α → (β → b.alphabet K) →+ b.alphabet K)

def natDepth (p : Nat.Primes) (n : ℕ) := -Real.log ‖(n : ℂ_[p])‖

def slabJets (U : ℝ) := tupleJets T I S σ m (fun i => Strip.rect b (D i) U) R

set_option maxHeartbeats 800000 in
theorem fixed_overlap (n : ℕ) (hn : n ≠ 0) (hu : 0 ≤ U) (hh : U ≤ H)
    (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (hj : ∀ i ∈ S, 2*m i ≤ b.n)
    (hm : ∀ i ∈ S, 0 < m i)
    (hb : ∀ i ∈ S, (D i).hi * H ≤ b.energy)
    (hg : ∀ i ∈ S, m i * (natDepth p n / (p.val:ℝ)^(σ i).1) ≤ (D i).lo * (H-U))
    (hl : ∀ i ∈ S, (D i).hi * U ≤ e * threshold p (σ i).1)
    (he : ∀ i ∈ S, e*m i ≤ l) (hd : l ≤ b.n)
    (A : BProbe L I (fun _ => β → b.alphabet K)) :
    ∃ Q : BProbe L I (fun _ => β → ModO K (p.val ^ l)), Q.Ceil U ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow p.val hd)) ≤
        (slabJets T I S σ m D R H).pull (scaleTuple n) ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow p.val hd)) ≤ A ∧
      Q.cap = (slabJets T I S σ m D R U).cap - (slabJets T I S σ m D R U).defect A := by
  let J := slabJets T I S σ m D R U
  have hf (i) (hi : i ∈ S) : (Strip.rect b (D i) U).Flat (D i) U :=
    Strip.rect_flat hu ((mul_le_mul_of_nonneg_left hh (D i).hi_pos.le).trans (hb i hi))
  have hlo (i) (hi : i ∈ S) : (Strip.rect b (D i) U).Low (e * threshold p (σ i).1) :=
    ((hf i hi).onBand.low (hf i hi).ceil).mono (hl i hi)
  have hc : J.Ceil U := ceil_finset_sup hu fun i hi =>
    ((T.ceil_jet I (σ i) (m i) (hf i hi).ceil).pull hu _).pull hu _
  have le : J ≤ (slabJets T I S σ m D R H).pull (scaleTuple n) := by
    refine tupleJets_cover T I S σ m _ R n hn _ hs hj hm fun i hi => ?_
    refine flat_tilt (hf i hi) (Strip.rect_flat (hu.trans hh) (hb i hi))
      (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)) ?_
    rw [Prism.w,map_natCast]
    exact hg i hi
  obtain ⟨Q,hq,hc',heq⟩ := tupleJets_descend T I S σ m (fun i => Strip.rect b (D i) U) R
    hu hs hj hlo he (pow_dvd_pow p.val hd) (A:=J ⊓ A) inf_le_left (hc.of_le inf_le_left)
  refine ⟨Q,hc',hq.trans_le (inf_le_left.trans le),hq.trans_le inf_le_right,?_⟩
  rw [heq,defect_inf,sub_sub_cancel]

end
end Erdos137.Price
#print axioms Erdos137.Price.fixed_overlap



namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {H U : ℝ}
  {β : Type} [Finite β] (N : ℕ) (σ : ℕ → Jets.Slot p K) (m : ℕ → ℕ)
  (D : ℕ → Band) (R Z W : ℕ → (β → b.alphabet K) →+ b.alphabet K)
  (x y : ℕ → 𝓞 K) (d : ℕ → ℝ)

theorem slab_summands (U : ℝ) :
    slabJets T I (range N) σ m D R U =
    (range N).sup (fun i => (T.jet I (σ i) (m i) (Strip.rect b (D i) U)).pull
      (literalRow T (R i))) := by
  rw [slabJets,tupleJets]
  exact Finset.sup_congr rfl fun i _ => pull_pull _ _ _

theorem covered_literal (r : (β → b.alphabet K) →+ b.alphabet K)
    (s : Jets.Slot p K) (j : ℕ) {g : Strip b} (hg : g.Ceil U) (hu : 0 ≤ U) :
    (T.jet I s j g).pull (literalRow T r) ≤
      (tap U : BProbe L I (fun _ => b.alphabet K)).pull (fun _ => r) := by
  refine (pull_pull (T.jet I s j g) T.lit (fun _ => r)).symm.trans_le ?_
  exact pull_mono _ ((le_tap hu).mpr ((T.ceil_jet I s j hg).pull hu _))

def pivotBill (U : ℝ) (i : ℕ) :=
  (m i : ℝ) * ((D i).len * (U-d i)) -
    (D i).width * (m i * (Scalar.price ((σ i).2 ((y i:K) / x i)) / (p.val:ℝ)^(σ i).1))

set_option maxHeartbeats 700000 in
theorem slab_defect (A : BProbe L I (fun _ => β → b.alphabet K))
    (hu : 0 ≤ U) (hd : ∀ i < N, 0 ≤ d i ∧ d i ≤ U)
    (hs : ∀ i < N, (σ i).1 ≤ b.shifts) (hj : ∀ i < N, 2*m i ≤ b.n)
    (hm : ∀ i < N, 0 < m i) (hb : ∀ i < N, (D i).hi * U ≤ b.energy)
    (hx : ∀ i < N, (x i:K) ≠ 0) (hy : ∀ i < N, (y i:K) ≠ 0)
    (hh : ∀ i < N, m i * P.w (σ i) (P.of (y i)) ≤ (D i).lo * (U - d i))
    (hz : ∀ i < N, (tap (d i) : BProbe L I (fun _ => b.alphabet K)).pull (fun _ => Z i) ≤ A)
    (hw : ∀ i < N, (T.jet I (σ i) (m i) (Strip.rect b (D i) U)).pull
      (literalRow T (W i)) ≤ slabJets T I (range i) σ m D R U ⊔ A)
    (he : ∀ i < N, ∀ t, modO _ (x i) * R i t = modO _ (y i) * Z i t + W i t) :
    (slabJets T I (range N) σ m D R U).defect A ≤
      ∑ i ∈ range N, pivotBill σ m D x y d U i := by
  rw [slab_summands]
  refine ordered_defects I A _ _ _ fun i hi => ?_
  rw [← slab_summands T I i σ m D R U]
  obtain ⟨hd0,hd1⟩ := hd i hi
  have hg := Strip.rect_flat hu (hb i hi)
  have hf := Strip.rect_flat hd0
    ((mul_le_mul_of_nonneg_left hd1 (D i).hi_pos.le).trans (hb i hi))
  have hp := hh i hi
  have ht := flat_tilt hf hg (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)) hp
  have high : (Strip.rect b (D i) U).High (D i) (m i * P.w (σ i) (P.of (y i))) := by
    refine ⟨hg.onBand,fun r hr => ?_⟩
    rw [hg.of_mem hr]
    exact hp.trans (mul_le_mul hr.1 (sub_le_self U hd0) (sub_nonneg.mpr hd1)
      ((D i).mem_pos hr).le)
  have hz' := (covered_literal T I (Z i) (σ i) (m i) hf.ceil hd0).trans (hz i hi)
  refine (pivot_literal T I (R i) (Z i) (W i) _ (hs i hi) (hj i hi) (hm i hi)
    (hx i hi) (hy i hi) high ht (hz'.trans le_sup_right) (hw i hi) (he i hi)).trans_eq ?_
  rw [pivotBill,hg.area,hf.area,mul_sub (D i).len]

end
end Erdos137.Price
#print axioms Erdos137.Price.slab_defect
