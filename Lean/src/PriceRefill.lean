import PriceCore
import PriceTurns
import PricePath

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Relative Erdos137.Scalar Erdos137.Up
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E F K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field F] [NumberField F] [Algebra F E] (v : FinPlace E)
  (A : LocalPair F E v.resPrime) {D : ℕ} (hd : 3 ≤ D)
  (Y : ℝ) (n : ℕ) (t : ℝ)

def measured (P : Prism v.resPrime E) (x y : Branch E D) :=
  P.w (realSlot v x) (P.eta (realSlot v y))

def meanContact (P : Prism v.resPrime E) (D : ℕ) :=
  contact (measured v P (D:=D)) (fun x => (meanOrder v Y n t x:ℝ))

def startOrder (F : Type) [Field F] [NumberField F] [Algebra F E] (x : Branch E D) :=
  n / 2 * core v hd F t x

theorem core_value (he : Even n) :
    contact (measured v A.Q (D:=D)) (fun x => (startOrder v hd n t F x:ℝ)) =
      (n/2:ℝ)^2 * coreContact (v:=v) A t := by
  have hh : ((n/2:ℕ):ℝ) = n/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel he.two_dvd
  simp only [startOrder,Nat.cast_mul,hh]
  rw [contact_scale (measured v A.Q) (fun x => (core v hd F t x:ℝ))]
  unfold core
  rw [scatter_contact _ _ (embed_inj v hd)]
  simp only [measured,embed_value]
  rfl

structure Refill (v : FinPlace E) {D : ℕ} (hd : 3 ≤ D) (F : Type) [Field F]
    [NumberField F] [Algebra F E] (Y : ℝ) (n : ℕ) (t : ℝ) where
  r : ℕ
  m : ℕ → Branch E D → ℕ
  k : ℕ → Branch E D
  first : m 0 = startOrder v hd n t F
  last : m r = meanOrder v Y n t
  next : ∀ s < r, ∀ i, m (s+1) i = m s i + if i = k s then 1 else 0

variable {v hd Y n t} in
def Refill.cost (B : Refill v hd F Y n t) (P : Prism v.resPrime E) :=
  ∑ s ∈ range B.r, P.w (realSlot v (B.k s)) (accrued P (realSlot v) (B.m s) (B.k s))

theorem refill_price (he : Even n) (hY : 9 ≤ Y) (ht : 0 < t) :
    ∃ B : Refill v hd F Y n t, B.cost A.Q =
      meanContact v Y n t A.Q D - (n/2:ℝ)^2 * coreContact (v:=v) A t := by
  obtain ⟨r,m,k,h₀,hr,hs,hp⟩ := priced_path A.Q (realSlot v (D:=D)) (realSlot_inj v)
    (startOrder v hd n t F) (meanOrder v Y n t) (core_le v hd (F:=F) n hY ht)
  refine ⟨⟨r,m,k,h₀,hr,fun s h i => by rw [hs s h i]; congr 2⟩,?_⟩
  rw [← core_value v A hd n t he]
  exact hp

variable [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K]
  {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)

include hm hg hu in
theorem mean_eval (P : Prism v.resPrime E) (hY : 1 ≤ Y)
    (hD : Nat.log v.resPrime.val ⌊Y⌋₊ ≤ D) :
    Shift.Pair.Eval (1/(v.resPrime.val:ℝ)) 1 (fun t => meanContact v Y n t P D)
      (atPlace hζ 1 Y (traceRow n) v.mathlib) := by
  have hz (g : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) (h : u < 1) :
      (traceRow n g).eval u = 0 := by
    rw [traceRow,traceTest_eval n hu.le,Trace.carry,Nat.floor_eq_zero.mpr h]
    simp
  have hc (g : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u) :
      (cutVal Y g u (traceRow n):ℝ) = observe Y (traceRow n) g u := by
    rw [cutVal,trace_observe _ _ _ _ hu,Nat.floor_natCast]
  have hk : measured v P (D:=D) = kernel hζ v :=
    funext fun i => funext fun j => (kernel_eq hζ hm hg hu v P i j).symm
  unfold meanContact
  rw [hk]
  exact cut_price hζ v _ hY hz hD hc

end
end Erdos137.Price
#print axioms Erdos137.Price.refill_price
#print axioms Erdos137.Price.mean_eval
