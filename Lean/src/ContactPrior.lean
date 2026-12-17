import ContactPast

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x u b : ℝ} {B : ShiftedJet P (m,φ) c d x} {A : Along (algebraMap F E) P Q}
  {W : Past Q φ m}
  [LinearOrder (fiber (algebraMap F E) φ)] {σ : fiber (algebraMap F E) φ} {j : ℕ}

theorem FullTurn.left (T : FullTurn B A W σ j) (τ : fiber (algebraMap F E) φ) :
    Q.eta (m,τ.val)^levelAt σ j τ ∣ B.liftedRow A T.M.a T.M.c :=
  ((T.kern T.M.a T.M.c).mp ⟨1,0,by simp,by simp⟩).1 τ

theorem FullTurn.pivot (T : FullTurn B A W σ 0) : B.liftedRow A T.M.a T.M.c = T.H.a := by
  exact T.H.left.trans (by rw [pow_zero,one_mul])

def FullTurn.toFirst (T : FullTurn B A W σ 0) : LayerOne B A σ (beforeCut σ) where
  a := T.M.a
  t := T.M.c
  live := by rw [T.pivot]; exact T.H.live
  old := by
    intro τ hτ
    apply (Q.ker ..).mpr
    simpa only [levelAt,if_pos (mem_filter.mp hτ).2,add_zero,pow_one] using T.left τ

def FullTurn.toSecond (T : FullTurn B A W σ 1) : LayerTwo B A σ (beforeCut σ) where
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

def FullTurn.off (T : FullTurn B A W σ j) := Q.ev (m,σ.val) T.M.c / Q.ev (m,σ.val) (A.map B.U)

def FullTurn.value (T : FullTurn B A W σ j) (n : ℕ) :=
  (∑ h ∈ range n, price (layer n h (Q.ev (m,σ.val) T.H.a) T.off
      (Q.ev (m,σ.val) T.M.d / Q.ev (m,σ.val) (A.map B.U))).det)
    - ((n:ℝ)+1)*(n/2:ℝ)^2*price (localProduct σ Q m j * Q.ev (m,σ.val) W.factor) - index n * B.L

theorem FullTurn.value_eq (T : FullTurn B A W σ j) (n : ℕ) :
    T.value n = discounted n B.L (Q.ev (m,σ.val) T.H.a) T.off (localProduct σ Q m j) -
      index n * W.cost σ / 2 := by
  have ht : localProduct σ Q m j ≠ 0 :=
    mul_ne_zero (priorProduct_ne Q m σ (by simp [beforeCut]))
      (pow_ne_zero _ (priorProduct_ne Q m σ (notMem_erase _ _)))
  have hu : T.value n = discounted n B.L (Q.ev (m,σ.val) T.H.a) T.off
      (localProduct σ Q m j * Q.ev (m,σ.val) W.factor) := by
    unfold FullTurn.value
    simp only [T.diag,discounted]
  rw [hu,discounted_eq _ _ _ _ _ T.H.live (mul_ne_zero ht (W.factor_ne σ)),
    discounted_eq _ _ _ _ _ T.H.live ht,price_mul ht (W.factor_ne σ),W.price_factor]
  ring

variable (X : ∀ σ : Branch E φ, FullTurn B A W σ 0)
  (Y : ∀ σ : Branch E φ, FullTurn B A W σ 1) (n : ℕ)

theorem firstFull_eq :
    ∑ σ, (X σ).value n =
      firstMinors (fun σ => (X σ).toFirst) n (fun σ => (X σ).off) -
        index n * (∑ σ : Branch E φ, W.cost σ) / 2 := by
  unfold firstMinors
  rw [mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [FullTurn.value_eq,rawFirst]
  simp only [FullTurn.toFirst,FullTurn.pivot,localProduct,pow_zero,mul_one]

theorem nextFull_eq :
    ∑ σ, (Y σ).value n =
      nextMinors (fun σ => (Y σ).toSecond) n (fun σ => (Y σ).off) -
        index n * (∑ σ : Branch E φ, W.cost σ) / 2 := by
  unfold nextMinors
  rw [mul_sum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [FullTurn.value_eq,rawSecond]
  simp only [FullTurn.toSecond,localProduct,pow_one]

variable [FiniteDimensional F E] [IsGalois ℚ E]
  (L : ∀ t : E →+* E, Nonempty (Along t Q Q))
  {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)

include L hr hF in
theorem full_lower (h : B.Realizes u b) (hc : ComparableTeich P) :
    firstRate n (finrank F E) (deltaLocal F E p) u x -
      index n * (∑ σ : Branch E φ, W.cost σ) / 2 ≤ ∑ σ, (X σ).value n ∧
    bothRate n (finrank F E) (deltaLocal F E p) u b x -
      index n * (∑ σ : Branch E φ, W.cost σ) ≤
      (∑ σ, (X σ).value n) + ∑ σ, (Y σ).value n := by
  rw [firstFull_eq,nextFull_eq]
  constructor
  · exact sub_le_sub (firstMinor_lower L hr hF _ _ _ h hc) le_rfl
  · have he := bothMinor_lower L hr hF (fun σ => (X σ).toFirst)
      (fun σ => (Y σ).toSecond) n (fun σ => (X σ).off) (fun σ => (Y σ).off) h hc
    unfold bothRate
    linarith only [he]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.full_lower
