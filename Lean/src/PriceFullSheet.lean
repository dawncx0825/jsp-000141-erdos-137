import PriceDeckGain
import PricePath
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] (P : Prism p K)
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (s : β → Jets.Slot p K) (d : β → α → ℕ)
  (R : β → Matrix α α P.R) (M : Matrix α α P.R) (t : β)

omit [DecidableEq β] [DecidableEq α] in
theorem depth_split :
    depthProd P s d = P.eta (s t)^(∑ i, d t i) *
      accrued P s (fun l => ∑ i, d l i) t := by
  simp only [depthProd,Finset.prod_pow_eq_pow_sum,accrued]
  exact (mul_prod_erase univ (fun l => P.eta (s l)^(∑ i, d l i)) (mem_univ t)).symm

omit [DecidableEq β] in
theorem quotient_rows (h : DepthBook P s d R M) :
    ∃ B : Matrix α α P.R, (∀ i j, (R t*M) i j = P.eta (s t)^d t i * B i j) ∧
      B.det = (R t).det * accrued P s (fun l => ∑ i, d l i) t := by
  choose u hu using h.zeros t
  let B := Matrix.of u
  have he : R t*M = diagonal (fun i => P.eta (s t)^d t i) * B := by
    ext i j
    rw [diagonal_mul]
    exact hu i j
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,det_diagonal,h.det,depth_split P s d t,
    Finset.prod_pow_eq_pow_sum,mul_left_comm] at hd
  exact ⟨B,hu,(mul_cancel_left_mem_nonZeroDivisors (pow_mem (P.eta_regular (s t)) _)).mp hd.symm⟩

theorem full_sheet (hs : Function.Injective s) (h : DepthBook P s d R M)
    (m : β → ℕ) (hm : ∀ l, (∑ j, d l j) = Fintype.card α * m l) :
    ∃ lag : ℝ, 0 ≤ lag ∧ ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} {b : Budget p}
      (T : Frame L P b) (I : Sector) {D : Band} {g : Strip b},
      (∀ l, (s l).1 ≤ b.shifts) → (∀ l i, 2*(d l i + 1) ≤ b.n) → g.High D lag →
      (deck T I s (fun l i => d l i + if l=t then 1 else 0) R g).cap ≤
        (deck T I s d R g).cap + Fintype.card α * g.area -
        D.width * (P.w (s t) (R t).det + Fintype.card α * P.w (s t) (accrued P s m t)) := by
  obtain ⟨B,hb,he⟩ := quotient_rows P s d R M t h
  have ha : B.det = (R t).det * accrued P s m t ^ Fintype.card α := by
    rw [he,accrued,accrued,← prod_pow]
    simp only [hm,← pow_mul,mul_comm (Fintype.card α)]
  have hn := accrued_live P s hs m t
  have hh : P.ev (s t) B.det ≠ 0 := by
    rw [ha,map_mul,map_pow]
    exact mul_ne_zero (h.live t) (pow_ne_zero _ hn)
  have hw : P.w (s t) B.det =
      P.w (s t) (R t).det + Fintype.card α * P.w (s t) (accrued P s m t) := by
    rw [ha,P.w_mul (h.live t) (by rw [map_pow];exact pow_ne_zero _ hn),P.w_pow]
  rw [← hw]
  refine deck_gain s d _ R t id hs M h B 1 hh ?_ ?_
  · intro l j
    by_cases ht : l=t
    · exact Or.inr ⟨ht,j,rfl,by simp [ht]⟩
    exact Or.inl (by simp [ht])
  · intro i j
    rw [Matrix.mul_one,hb]
    simp
end
end Erdos137.Price
#print axioms Erdos137.Price.full_sheet
