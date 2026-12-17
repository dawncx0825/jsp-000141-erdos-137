import PriceCutFinal
import PriceSpan

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

variable {β : Type} [Finite β] {U d v : ℝ}
  (A : BProbe L I (fun _ => β → b.alphabet K))

theorem residual_jet (R Z W : Form (b.alphabet K) β) (y : 𝓞 K)
    (hd : 0 ≤ d) (hv : d ≤ v) (hu : v ≤ U)
    (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n) (hb : D.hi * U ≤ b.energy)
    (hy : (y:K) ≠ 0) (hh : j * P.w s (P.of y) ≤ D.lo * (v-d))
    (hz : (T.jet I s j (Strip.rect b D d)).pull (literalRow T Z.toAddMonoidHom) ≤ A)
    (hw : (tap v : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => W.toAddMonoidHom) ≤ A)
    (heq : ∀ t, R t = modO _ y * Z t + W t) :
    ((T.jet I s j (Strip.rect b D U)).pull (literalRow T R.toAddMonoidHom)).defect A ≤
      (j:ℝ) * (D.len * (U-d)) - D.width * (j * (Scalar.price (s.2 (y:K)) / (p.val:ℝ)^s.1)) := by
  by_cases hm : j = 0
  · simp [hm,T.jet_zero I hs,defect]
  have h₀ := hd.trans hv
  have hg := Strip.rect_flat (h₀.trans hu) hb
  have hv' := Strip.rect_flat h₀
    ((mul_le_mul_of_nonneg_left hu D.hi_pos.le).trans hb)
  have hf := Strip.rect_flat hd
    ((mul_le_mul_of_nonneg_left (hv.trans hu) D.hi_pos.le).trans hb)
  have ht := flat_tilt hf hv' (mul_nonneg (Nat.cast_nonneg _) (P.w_nonneg ..)) hh
  have high : (Strip.rect b D v).High D (j * P.w s (P.of y)) := by
    refine ⟨hv'.onBand,fun r hr => ?_⟩
    rw [hv'.of_mem hr]
    exact hh.trans (mul_le_mul hr.1 (sub_le_self _ hd) (sub_nonneg.mpr hv) (D.mem_pos hr).le)
  have hle : Strip.rect b D v ≤ Strip.rect b D U :=
    (Strip.le_rect (h₀.trans hu)).mpr ⟨hv'.onBand,fun r hr => (hv'.ceil r hr).trans hu⟩
  have hw' := (covered_literal T I W.toAddMonoidHom s j hv'.ceil h₀).trans hw
  refine (delayed_literal T I R.toAddMonoidHom Z.toAddMonoidHom W.toAddMonoidHom 0 A hs hj
    (Nat.pos_of_ne_zero hm) (x:=1) (by simp) hy hg.onBand high hle ht hz hw' ?_ ?_).trans_eq ?_
  · have h : literalRow T (β:=β) 0 = 0 := by funext i; ext t; simp [literalRow]
    rw [h,pull_zero];exact bot_le
  · intro t
    simp [heq]
  · simp only [hg.area,hf.area,mul_sub D.len]
    simp

end
end Erdos137.Price
#print axioms Erdos137.Price.residual_jet

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector) {s : Jets.Slot p K} {j : ℕ} {g : Strip b} {D : Band}
  {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

open Scalar
variable {α β : Type} [Fintype α] [DecidableEq α] [Finite β]
    (A : BProbe L I (fun _ => β → b.alphabet K))
    (q : α → ℕ) (r : α → Form (b.alphabet K) β)

open Erdos137.Scalar.Frame
variable {J : Type} [Fintype J] [LinearOrder J] (d : J → ℕ)
    (c : J → α → 𝓞 K) (y : J → 𝓞 K) (z : α → 𝓞 K)
    {C : Matrix α J K} {x : J → α → K}

variable {U : ℝ} (Z W : J → Form (b.alphabet K) β) (t v : J → ℝ)



theorem jet_out_defect (hs : s.1 ≤ b.shifts)
    (hd : ∀ i, 2*d i ≤ b.n) (hb : D.hi * U ≤ b.energy)
    (hy : ∀ i, (y i:K) ≠ 0)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U)
    (hh : ∀ i, d i * P.w s (P.of (y i)) ≤ D.lo * (v i-t i))
    (hZ : ∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
      (literalRow T (Z i).toAddMonoidHom) ≤ A)
    (hW : ∀ i, (tap (v i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (W i).toAddMonoidHom) ≤ A)
    (he : ∀ i a, mixO r (c i) a = modO _ (y i) * Z i a + W i a) :
    (pile T I d (fun l => mixO r (c l)) s (Strip.rect b D U)).defect A ≤
      rowFee d t D U - D.width * ((∑ i, (d i:ℝ) * price (s.2 (y i:K))) / (p.val:ℝ)^s.1) := by
  unfold pile rowFee
  refine (defect_mono le_rfl (Finset.sup_const_le (s:=(univ : Finset J)) (a:=A))).trans ?_
  refine (defect_finset_sup _ _ _).trans ?_
  rw [sum_div,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨ht₀,ht₁,ht₂⟩ := ht i
  rw [mul_div_assoc]
  exact residual_jet T I A (mixO r (c i)) (Z i) (W i) (y i) ht₀ ht₁ ht₂ hs (hd i) hb
    (hy i) (hh i) (hZ i) (hW i) (he i)

set_option maxHeartbeats 800000 in
theorem jet_cut_final (k : J → 𝓞 K) (hk : ∀ i, (k i:K) ≠ 0) (hs : s.1 ≤ b.shifts) (hU : 0 ≤ U) (hb : D.hi * U ≤ b.energy)
    (N : ℕ) (hn : 2*N ≤ b.n) (hq : ∀ i, q i ≤ N) (hd : ∀ i, d i ≤ N)
    (f : ℕ → K) (hf : ∀ j < N, f (j+1) ≠ 0)
    (hx : ∀ j < N, ExactCut q d (j+1) C (fun i => x i.val) ((f (j+1))^2))
    (hy : ∀ i, (y i:K) ≠ 0) (hz : ∀ i, (z i:K) ≠ 0)
    (hc : ∀ j i, (c j i:K) * z i = ((y j:K) * k j) * x j i)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i ∧ v i ≤ U)
    (hh : ∀ i, d i * P.w s (P.of (y i)) ≤ D.lo * (v i-t i))
    (hZ : ∀ i, (T.jet I s (d i) (Strip.rect b D (t i))).pull
      (literalRow T (Z i).toAddMonoidHom) ≤ A)
    (hW : ∀ i, (tap (v i) : BProbe L I (fun _ => b.alphabet K)).pull
      (fun _ => (W i).toAddMonoidHom) ≤ A)
    (he : ∀ i a, mixO r (c i) a = modO _ (y i) * Z i a + W i a) :
    (pile T I q r s (Strip.rect b D U)).defect A ≤
      rowFee d t D U + D.width * (((∑ j ∈ range N, price (s.2 (f (j+1)))) +
           (∑ i, (d i:ℝ) * price (s.2 (k i:K))) -
        ∑ i, (q i:ℝ) * price (s.2 (z i:K))) / (p.val:ℝ)^s.1) := by
  have hm (i) : 2*d i ≤ b.n := (Nat.mul_le_mul_left _ (hd i)).trans hn
  let a (i : J) := y i * k i
  have ha (i : J) : (a i:K) ≠ 0 := mul_ne_zero (hy i) (hk i)
  have h₁ := cut_defect T I q r d c a z hs (Strip.rect_flat hU hb).onBand N hn hq hd
    f hf hx ha hz hc
  have h₂ := jet_out_defect T I A r d c y Z W t v hs hm hb hy ht hh hZ hW he
  have heq (i : J) : price (s.2 (a i:K)) = price (s.2 (y i:K)) + price (s.2 (k i:K)) := by
    change price (s.2 ((y i:K) * k i)) = _
    rw [map_mul,price_mul ((map_ne_zero _).mpr (hy i)) ((map_ne_zero _).mpr (hk i))]
  simp only [heq,mul_add,sum_add_distrib] at h₁
  refine (defect_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

end
end Erdos137.Price
#print axioms Erdos137.Price.jet_cut_final
