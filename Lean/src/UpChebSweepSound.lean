import UpChebSweepRows
import UpChebSweepLedger

namespace Erdos137.Calibration.Edge.Half
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    (p : Fin G) (t : Fin (n+n))
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t

variable {α β : Type} (θ : Fin n → Fin (n+n)) (C : Menu K α β σ G (n+n))
    (d : History G σ)
local notation "m₀" => width p n

variable (x : State K σ G (n+n)) {B H D : ℝ}

theorem factor_legal (hx : Valid B H p.val x) (hB : 1 ≤ B) (hH : 0 ≤ H) (q : Fin G) :
    Legal B H (factors p x q) 0 := by
  by_cases h : q = p
  · subst q
    rw [factors_here]
    exact legal_one hB hH
  rw [factors_off p x q h]
  refine ⟨(Matrix.isUnit_submatrix_equiv (finCongr (width_off p q h))
    (finCongr (width_off p q h))).mpr (hx.test q).unit,?_,(legal_one (K:=K) (n:=width p n q) hB hH).box⟩
  exact fun i τ j => (hx.test q).small _ τ _

theorem prime_le {n : ℕ} (p : Fin G) (K : Type) [Field K] [NumberField K]
    (hB : 1 ≤ B) (q : Fin G) :
    (2*B)^(3^(width p n q)*Module.finrank ℚ K) ≤
      (2*B)^(3^(n+n)*Module.finrank ℚ K) :=
  pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (width_le p q)))

variable {v : FinPlace K}
theorem sound (hx : Valid B H p.val x) (hB : 1 ≤ B) (hH : 0 ≤ H)
    (hp : (2*B)^(3^(n+n)*Module.finrank ℚ K) < v.resPrime.val)
    (hv : v.abv (discr K) = 1)
    (hs : C.R.envelope.hi ≤ v.resPrime.val * C.R.envelope.lo) :
    Sound (factors p x) (ledger p θ C d) C.N v B :=
  ⟨fun q => (factor_legal p x hx hB hH q).unit,hB,
    fun q => (factor_legal p x hx hB hH q).small,
    fun q => lt_of_le_of_lt (prime_le p K hB q) hp,hv,hs,
    fun k hk a ha _ => C.order d k hk a ha _⟩

theorem lane_bounds (hx : Valid B H p.val x) (hD : 0 ≤ D) (g : Rows) :
    laneBase (m:=fun _ : Fin G => n+n) p t D x.step g ∈ Set.Icc 0 (D+G*H) := by
  refine ⟨add_nonneg hD (sum_nonneg fun q _ => ((hx.test q).box.2 _).1),?_⟩
  unfold laneBase
  apply add_le_add_right
  have hsum : (∑ q, x.step q (g.val q)) ≤ (G:ℝ)*H := by
    simpa using sum_le_sum (s:=univ) (fun q _ => ((hx.test q).box.2 (g.val q)).2)
  rw [← sum_erase_add _ _ (mem_univ p),(hx.fresh p le_rfl).2,Pi.zero_apply,add_zero] at hsum
  exact hsum

theorem lane_range (hx : Valid B H p.val x) (hH : 0 ≤ H) (hD : 0 ≤ D) (g : Rows) :
    DepthRange (laneBase (m:=fun _ : Fin G => n+n) p t D x.step g)
      (D+G*H+H) (evenDepth n H) := by
  have he := even_range (n:=n) hH
  have hg := lane_bounds p t x hx hD g
  exact ⟨hg.1,he.nonneg,he.order,add_le_add hg.2 (by simp [evenDepth])⟩

theorem level_anti (hx : Valid B H p.val x) (D z : ℝ) :
    Antitone (level p t x D z) := by
  intro y w hy
  refine add_le_add_left (add_le_add_right (sum_le_sum fun q hq => ?_) _) _
  have h := (mem_erase.mp hq).1
  rw [restore_off p t _ q h,restore_off p t _ q h]
  exact (hx.test q).box.1 (hy q)

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.sound
#print axioms Erdos137.Calibration.Edge.Half.level_anti
