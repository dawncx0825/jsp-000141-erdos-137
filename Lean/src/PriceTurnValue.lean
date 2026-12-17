import PriceTurnDivide
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {Q : Prism p E} {φ : F →+* ℂ_[p]} {m : ℕ}
  {c d x : ℝ} {B : ShiftedJet P (m,φ) c d x} {A : Along (algebraMap F E) P Q}
  {W : Past Q φ m} [LinearOrder (Relative.Branch E φ)] {σ : Relative.Branch E φ} {j : ℕ}
  (T : FullTurn B A W σ j)

def columnPair {R : Type} (M : Columns R) := !![M.a,M.b;M.c,M.d]

theorem columnPair_det {R : Type} [CommRing R] (M : Columns R) :
    (columnPair M).det = M.det := by simp [columnPair,det_fin_two,Columns.det]

variable {β : Type} [Fintype β] {f : β → Slot p E} {k : β → ℕ}
  {R Y : β → Matrix (Fin 2) (Fin 2) Q.R} {t : β}

theorem turn_diagonal (H : SymBook Q f k R Y (columnPair T.M) t)
    (hf : f t = (m,σ.val)) (hk : k t = j) :
    Q.ev (f t) (Y t 0 0)*Q.ev (f t) (Y t 1 1) =
      Q.ev (f t) (R t).det * (localProduct σ Q m j * Q.ev (f t) W.factor) := by
  have he := congrArg Matrix.det (H.atRow t)
  have hdet (a : Q.R) : (!![a,0;0,1]).det = a := by simp [det_fin_two]
  rw [det_mul,columnPair_det,T.det,det_mul,hdet,hf,hk,mul_left_comm] at he
  have hd := (mul_cancel_left_mem_nonZeroDivisors
    (pow_mem (Q.eta_regular (m,σ.val)) j)).mp he
  have hz := congrArg (Q.ev (f t)) hd.symm
  have hp : Q.ev (f t) (∏ τ ∈ univ.erase σ, Q.eta (m,τ.val)^levelAt σ j τ) =
      localProduct σ Q m j := by rw [hf,product_level]
  rw [map_mul,map_mul,hp,det_fin_two (Y t),map_sub,map_mul,map_mul,H.zero,zero_mul,sub_zero] at hz
  exact hz

set_option maxHeartbeats 800000 in
theorem turn_value [DecidableEq β] (H : SymBook Q f k R Y (columnPair T.M) t)
    (hs : Function.Injective f) (hf : f t = (m,σ.val)) (hk : k t = j)
    {z δ : ℝ} (hr : price (Q.ev (f t) (R t).det) = z + x)
    (ha : price (Q.ev (f t) (Y t 0 0)) = price (Q.ev (m,σ.val) T.H.a) + z + δ - B.L + x/2)
    (n : ℕ) :
    DeckCharge f (fun l => rho n (R l)) (turnDepth k n)
      (turnDepth (fun l => k l + if l=t then 1 else 0) n)
      ((T.raw n + index n * δ + ∑ i : Fin (n+1), (i.val:ℝ)*((i.val:ℝ)*z+n/2*x))/(p.val:ℝ)^m) := by
  have he := turn_diagonal T H hf hk
  have hu : localProduct σ Q m j ≠ 0 :=
    mul_ne_zero (priorProduct_ne Q m σ (by simp [beforeCut]))
      (pow_ne_zero _ (priorProduct_ne Q m σ (notMem_erase _ _)))
  have hw := mul_ne_zero hu (W.factor_ne σ)
  have hw' : localProduct σ Q m j * Q.ev (f t) W.factor ≠ 0 := hf.symm ▸ hw
  have hn := mul_ne_zero_iff.mp (he.trans_ne (mul_ne_zero (H.live t) hw'))
  have hp : price (Q.ev (f t) (Y t 0 0)*Q.ev (f t) (Y t 1 1)) =
      price (Q.ev (m,σ.val) T.H.a * (Q.ev (m,σ.val) T.M.d / Q.ev (m,σ.val) (A.map B.U))) + z + x := by
    rw [he,price_mul (H.live t) hw',hr,T.diag,mul_div_cancel₀ _ T.H.live,hf]
    ring
  have hd : Q.ev (m,σ.val) T.M.d / Q.ev (m,σ.val) (A.map B.U) ≠ 0 :=
    T.diag.trans_ne (div_ne_zero hw T.H.live)
  have h := H.turn hs hn.1 hn.2 n
  apply Eq.mp _ h
  congr 1
  simp only [Prism.w,H.stage_layer,← sum_div]
  change (∑ h ∈ range n, price (layer n h _ _ _).det) / _ = _
  rw [price_turn_ratio (v:=T.off) n T.H.live hd hn.1 hn.2 ha hp]
  rw [show (f t).1 = m from congrArg Prod.fst hf]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.turn_value
