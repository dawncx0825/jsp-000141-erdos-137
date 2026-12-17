import PriceSliceGain
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Frame L P b) (I : Sector)
  {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (s : β → Jets.Slot p K) (d d' : β → α → ℕ) (R : β → Matrix α α P.R)
  (t : β) (ν : κ → α)

def rowsAt (R : Matrix α α P.R) (ν : κ → α) : Matrix κ α P.R :=
  R.submatrix ν id

theorem slice_axis (σ : Jets.Slot p K) (e : κ → ℕ) (R : Matrix κ α P.R) (g : Strip b) :
    sliceRead T I σ e R g = univ.sup (fun i =>
      (T.jet I σ (e i) g).pull (word T (axis T) (R i))) := by
  simp only [sliceRead,pull_finset_sup,pull_pull]
  rfl

theorem deck_axis (g : Strip b) :
    deck T I s d R g = univ.sup (fun l => univ.sup (fun i =>
      (T.jet I (s l) (d l i) g).pull (word T (axis T) (R l i)))) := by
  simp only [deck,sheet,pull_finset_sup,pull_pull]
  rfl

theorem deck_contains (g : Strip b) :
    sliceRead T I (s t) (fun i => d t (ν i)) (rowsAt (R t) ν) g ≤ deck T I s d R g := by
  rw [slice_axis,deck_axis]
  exact Finset.sup_le fun i _ => Finset.le_sup_of_le (mem_univ t)
    (Finset.le_sup_of_le (mem_univ (ν i)) le_rfl)

theorem deck_grows (g : Strip b)
    (h : ∀ l j, d' l j = d l j ∨ (l=t ∧ ∃ i, j=ν i ∧ d' l j=d l j+1)) :
    deck T I s d' R g ≤ deck T I s d R g ⊔
        sliceRead T I (s t) (fun i => d t (ν i)+1) (rowsAt (R t) ν) g := by
  rw [slice_axis,deck_axis,deck_axis]
  refine Finset.sup_le fun l _ => Finset.sup_le fun j _ => ?_
  rcases h l j with he|⟨rfl,i,rfl,he⟩
  · rw [he]
    exact le_sup_of_le_left (Finset.le_sup_of_le (mem_univ l)
      (Finset.le_sup_of_le (mem_univ j) le_rfl))
  · rw [he]
    exact le_sup_of_le_right (Finset.le_sup_of_le (mem_univ i) le_rfl)

variable [DecidableEq α] [DecidableEq β] [DecidableEq κ]
set_option maxHeartbeats 800000 in
theorem deck_gain (hs : Function.Injective s) (M : Matrix α α P.R)
    (hm : DepthBook P s d R M) (B : Matrix κ κ P.R) (N : Matrix κ α P.R)
    (hb : P.ev (s t) B.det ≠ 0)
    (h : ∀ l j, d' l j = d l j ∨ (l=t ∧ ∃ i, j=ν i ∧ d' l j=d l j+1))
    (he : ∀ i j, P.eta (s t)^(d t (ν i)+1) ∣
      (R t*M) (ν i) j - P.eta (s t)^d t (ν i) * (B*N) i j) :
    ∃ lag : ℝ, 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p}
      (T : Frame L P b) (I : Sector) {D : Band} {g : Strip b},
      (∀ l, (s l).1 ≤ b.shifts) → (∀ l i, 2*(d l i + 1) ≤ b.n) → g.High D lag →
      (deck T I s d' R g).cap ≤ (deck T I s d R g).cap +
        Fintype.card κ * g.area - D.width * P.w (s t) B.det := by
  obtain ⟨r,hr,h₁⟩ := deck_saturated s d R M hs hm
  refine ⟨P.w (s t) B.det + r,add_nonneg (P.w_nonneg ..) hr,?_⟩
  intro ι u L b T I D g hshift hj hg
  have hA := h₁ T I g hshift (fun l j => by have := hj l j;omega)
  have hx := slice_gain T I (deck T I s d R g) (fun i => d t (ν i)) (rowsAt (R t) ν)
    (hshift t) (fun i => hj t (ν i)) M B N he hb (deck_contains T I s d R t ν g) hr hg hA
  rw [defect,sup_comm] at hx
  linarith only [hx,cap_mono (deck_grows T I s d d' R t ν g h)]

end
end Erdos137.Price
#print axioms Erdos137.Price.deck_gain
