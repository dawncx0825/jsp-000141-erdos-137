import ContactBranch

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x} {A : Along (algebraMap F E) P Q}
  [LinearOrder (fiber (algebraMap F E) φ)] {σ : fiber (algebraMap F E) φ} {j : ℕ}

theorem Turn.left (T : Turn B A σ j) (τ : fiber (algebraMap F E) φ) :
    Q.eta (m,τ.val)^levelAt σ j τ ∣ B.liftedRow A T.M.a T.M.c :=
  (T.kern T.M.a T.M.c).mp ⟨1,0,by simp,by simp⟩ τ

theorem Turn.pivot (T : Turn B A σ 0) : B.liftedRow A T.M.a T.M.c = T.H.a := by
  exact T.H.left.trans (by rw [pow_zero,one_mul])

def Turn.toFirst (T : Turn B A σ 0) : LayerOne B A σ (beforeCut σ) where
  a := T.M.a
  t := T.M.c
  live := by rw [T.pivot]; exact T.H.live
  old := by
    intro τ hτ
    apply (Q.ker ..).mpr
    simpa only [levelAt,if_pos (mem_filter.mp hτ).2,add_zero,pow_one] using T.left τ

def Turn.toSecond (T : Turn B A σ 1) : LayerTwo B A σ (beforeCut σ) where
  a := T.M.a
  t := T.M.c
  z := T.H.a
  eq := T.H.left.trans (by rw [pow_one])
  live := T.H.live
  first := by
    intro τ hτ
    apply (Q.ker ..).mpr
    exact dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) (T.left ⟨τ,mem_fiber.mpr hτ⟩)
  old := by
    intro τ hτ
    simpa only [levelAt,if_pos (mem_filter.mp hτ).2] using T.left τ

def Turn.off (T : Turn B A σ j) := Q.ev (m,σ.val) T.M.c / Q.ev (m,σ.val) (A.map B.U)

def Turn.value (T : Turn B A σ j) (n : ℕ) :=
  (∑ h ∈ range n, price (layer n h (Q.ev (m,σ.val) T.H.a) T.off
      (Q.ev (m,σ.val) T.M.d / Q.ev (m,σ.val) (A.map B.U))).det)
    - ((n:ℝ)+1)*(n/2:ℝ)^2*price (localProduct σ Q m j) - index n * B.L

theorem Turn.value_eq (T : Turn B A σ j) (n : ℕ) :
    T.value n = discounted n B.L (Q.ev (m,σ.val) T.H.a) T.off (localProduct σ Q m j) := by
  unfold Turn.value
  simp only [T.diag,discounted]

variable (X : ∀ σ : fiber (algebraMap F E) φ, Turn B A σ 0)
  (Y : ∀ σ : fiber (algebraMap F E) φ, Turn B A σ 1) (n : ℕ)

theorem firstTurns_eq :
    ∑ σ, (X σ).value n = firstMinors (fun σ => (X σ).toFirst) n (fun σ => (X σ).off) := by
  unfold firstMinors
  refine sum_congr rfl fun σ _ => ?_
  rw [Turn.value_eq,rawFirst]
  simp only [Turn.toFirst,Turn.pivot,localProduct,pow_zero,mul_one]

theorem nextTurns_eq :
    ∑ σ, (Y σ).value n = nextMinors (fun σ => (Y σ).toSecond) n (fun σ => (Y σ).off) := by
  unfold nextMinors
  refine sum_congr rfl fun σ _ => ?_
  rw [Turn.value_eq,rawSecond]
  simp only [Turn.toSecond,localProduct,pow_one]

variable [FiniteDimensional F E] [IsGalois ℚ E]
  (W : ∀ t : E →+* E, Nonempty (Along t Q Q))
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

include W hr hF in
theorem turns_lower (h : B.Realizes u b) (hc : ComparableTeich P) :
    index n * (finrank F E * firstValue u x + deltaLocal F E p / 2) ≤ ∑ σ, (X σ).value n ∧
    index n * (finrank F E * secondValue u b x + 4 * deltaLocal F E p / 2) ≤
      (∑ σ, (X σ).value n) + ∑ σ, (Y σ).value n := by
  rw [firstTurns_eq,nextTurns_eq]
  exact ⟨firstMinor_lower W hr hF _ _ _ h hc,bothMinor_lower W hr hF _ _ _ _ _ h hc⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.turns_lower
