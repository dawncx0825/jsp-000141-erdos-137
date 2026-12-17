import PriceFullSheet
import PriceDepthExists
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {α β : Type} [Fintype α] [Fintype β]
  (s : β → Jets.Slot p K) (R : β → Matrix α α P.R)
  (d d' : β → α → ℕ)

def DeckCharge (c : ℝ) : Prop :=
  ∃ (lag : ℝ) (n : ℕ), 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {b : Budget p} (T : Frame L P b) (I : Sector) {D : Band} {g : Strip b},
    (∀ l, (s l).1 ≤ b.shifts) → n ≤ b.n → g.High D lag →
      (deck T I s d' R g).cap - (depthSum d':ℝ)*g.area ≤
        (deck T I s d R g).cap - (depthSum d:ℝ)*g.area - D.width*c

theorem deck_same : DeckCharge s R d d 0 := by
  exact ⟨0,0,le_rfl,fun _ _ _ _ _ => by simp⟩

variable {s R d d'} {d'' : β → α → ℕ} {c c' : ℝ}

theorem DeckCharge.chain (h : DeckCharge s R d d' c) (h' : DeckCharge s R d' d'' c') :
    DeckCharge s R d d'' (c+c') := by
  obtain ⟨r,k,hr,h⟩ := h
  obtain ⟨u,l,hu,h'⟩ := h'
  refine ⟨max r u,max k l,hr.trans (le_max_left ..),?_⟩
  intro ι μ L b T I D g hs hn hg
  have ha := h T I hs ((le_max_left _ _).trans hn) (hg.mono (le_max_left ..))
  have hb := h' T I hs ((le_max_right _ _).trans hn) (hg.mono (le_max_right ..))
  linarith only [ha,hb]

theorem DeckCharge.weak (h : DeckCharge s R d d' c) (hc : c' ≤ c) :
    DeckCharge s R d d' c' := by
  obtain ⟨r,k,hr,h⟩ := h
  refine ⟨r,k,hr,?_⟩
  intro ι μ L b T I D g hs hn hg
  exact (h T I hs hn hg).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hc D.width_pos.le) _)

theorem deck_path (N : ℕ) (m : ℕ → β → α → ℕ) (a : ℕ → ℝ)
    (h : ∀ j < N, DeckCharge s R (m j) (m (j+1)) (a j)) :
    DeckCharge s R (m 0) (m N) (∑ j ∈ range N, a j) := by
  induction N with
  | zero => rw [sum_range_zero];exact deck_same _ _ _
  | succ N ih =>
    rw [sum_range_succ]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).chain (h _ (Nat.lt_succ_self _))

variable [DecidableEq α] [DecidableEq β]
theorem charge_full (hs : Function.Injective s) (hr : ∀ l, P.ev (s l) (R l).det ≠ 0)
    (m : β → ℕ) (hm : ∀ l, (∑ j, d l j) = Fintype.card α * m l)
    (t : β) (he : ∀ l j, d' l j = d l j + if l=t then 1 else 0) :
    DeckCharge s R d d'
      (P.w (s t) (R t).det + Fintype.card α * P.w (s t) (accrued P s m t)) := by
  obtain ⟨M,hM⟩ := depth_exists P s d R hs hr
  obtain ⟨lag,hl,h⟩ := full_sheet P s d R M t hs hM m hm
  have hd : depthSum d' = depthSum d + Fintype.card α := by
    simp [depthSum,he,sum_add_distrib]
  refine ⟨lag,univ.sup (fun l => univ.sup (fun i => 2*(d l i+1))),hl,?_⟩
  intro ι μ L b T I D g ht hn hg
  have hj (l) (i) : 2*(d l i + 1) ≤ b.n :=
    (le_sup_of_le (mem_univ l) (le_sup (f:=fun i => 2*(d l i+1)) (mem_univ i))).trans hn
  have he' : d' = fun l i => d l i + if l=t then 1 else 0 := funext fun l => funext (he l)
  rw [hd,Nat.cast_add,he']
  linarith only [h T I ht hj hg]

end
end Erdos137.Price
#print axioms Erdos137.Price.charge_full
