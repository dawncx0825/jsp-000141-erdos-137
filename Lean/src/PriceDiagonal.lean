import PricePrism
import ContactReady

namespace Erdos137.Relative
open Real Finset NumberField Erdos364.Relative Scalar
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

theorem ordered_half {G : Type} [LinearOrder G] [Fintype G] (C : G → G → ℝ)
    (hs : ∀ i j, C i j = C j i) (hz : ∀ i, C i i = 0) :
    (∑ i, ∑ j, if j < i then C i j else 0) = (∑ i, ∑ j, C i j) / 2 := by
  have he : (∑ i, ∑ j, if j < i then C i j else 0) = ∑ i, ∑ j, if i < j then C i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_two]
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h,h.not_gt]
  · subst j; simp [hz]
  · simp [h,h.not_gt]

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} {B : ShiftedJet P (m,φ) c d x} {A : Along (algebraMap F E) P Q}
  {W : Past Q φ m} {σ : Branch E φ} {j : ℕ}

def connection (Q : Prism p E) (m : ℕ) (σ : Branch E φ) (i : ℕ) (τ : Branch E φ) :=
  Q.w (m,σ.val) (Q.eta (i,τ.val))

theorem connect_symm (Q : Prism p E) (m i : ℕ) (σ τ : Branch E φ) :
    connection Q m σ i τ = connection Q i τ m σ := Price.prism_swap Q _ _

theorem connect_self (Q : Prism p E) (m : ℕ) (σ : Branch E φ) :
    connection Q m σ m σ = 0 := by simp [connection,Prism.w]

variable [LinearOrder (Branch E φ)]

theorem local_cost (Q : Prism p E) (m j : ℕ) (σ : Branch E φ) :
    price (localProduct σ Q m j) / (p.val:ℝ)^m =
      ∑ τ, (levelAt σ j τ : ℝ) * connection Q m σ m τ := by
  rw [← product_level]
  change Q.w (m,σ.val) _ = _
  rw [Q.w_prod]
  · simp only [Prism.w_pow,connection]
    rw [sum_erase_eq_sub (mem_univ σ)]
    simp [Prism.w]
  intro τ hτ
  rw [map_pow]
  exact pow_ne_zero _ (Q.ev_eta_ne (fun h => (mem_erase.mp hτ).1 (Subtype.ext (congrArg Prod.snd h).symm)))

theorem local_cost_sum (Q : Prism p E) (φ : F →+* ℂ_[p]) [LinearOrder (Branch E φ)] (m j : ℕ) :
    (∑ σ : Branch E φ, price (localProduct σ Q m j) / (p.val:ℝ)^m) =
      ((j:ℝ)+1/2) * ∑ σ : Branch E φ, ∑ τ, connection Q m σ m τ := by
  have he := ordered_half (fun σ τ : Branch E φ => connection Q m σ m τ)
    (connect_symm Q m m) (connect_self Q m)
  simp only [local_cost,levelAt,Nat.cast_add,add_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    ite_mul,one_mul,zero_mul,sum_add_distrib,← mul_sum]
  rw [he]
  ring

theorem past_cost (W : Past Q φ m) (σ : Branch E φ) :
    price (Q.ev (m,σ.val) W.factor) / (p.val:ℝ)^m =
      ∑ i : Fin m, ∑ τ, (W.k i.val:ℝ) * connection Q m σ i.val τ := by
  rw [W.price_factor,Past.cost]
  simp only [sum_div,mul_div_assoc,connection,price,Prism.w]

def FullTurn.raw (T : FullTurn B A W σ j) (n : ℕ) :=
  (∑ h ∈ range n, price (T.minor n h).det) - index n * B.L

theorem turn_cost (T : FullTurn B A W σ j) (n : ℕ) :
    T.raw n - T.value n =
      ((n:ℝ)+1)*(n/2:ℝ)^2 * (price (localProduct σ Q m j) + price (Q.ev (m,σ.val) W.factor)) := by
  have ht : localProduct σ Q m j ≠ 0 :=
    mul_ne_zero (priorProduct_ne Q m σ (by simp [beforeCut]))
      (pow_ne_zero _ (priorProduct_ne Q m σ (notMem_erase _ _)))
  rw [FullTurn.raw,T.minor_price,price_mul ht (W.factor_ne σ)]
  ring

theorem turn_cost_sum (T : ∀ σ : Branch E φ, FullTurn B A W σ j) (n : ℕ) :
    ((∑ σ, (T σ).raw n) - (∑ σ, (T σ).value n)) / (p.val:ℝ)^m =
      ((n:ℝ)+1)*(n/2:ℝ)^2 *
      (((j:ℝ)+1/2) * (∑ σ : Branch E φ, ∑ τ, connection Q m σ m τ) +
        ∑ σ : Branch E φ, ∑ i : Fin m, ∑ τ, (W.k i.val:ℝ) * connection Q m σ i.val τ) := by
  rw [← sum_sub_distrib]
  simp only [turn_cost,← mul_sum,sum_add_distrib,mul_div_assoc,add_div,sum_div,past_cost]
  rw [local_cost_sum]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.turn_cost_sum
