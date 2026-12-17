import UpChebSweepWord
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

/-- Only the current letter is replaced. The same restriction handles both halves. -/
def liftAt (q : Fin G) (j : Fin (width p n q)) : Fin (n+n) :=
  if h : q = p then θ (j.cast (by rw [h,width_here])) else j.cast (width_off p q h)

theorem lift_off (q : Fin G) (h : q ≠ p) (j : Fin (width p n q)) :
    liftAt p θ q j = j.cast (width_off p q h) := dite_eq_right h

def ledger : Ledger K (Fin G) α β (width p n) :=
  { C.R with q := fun u a j => (C.ledger d).q u a (liftAt p θ (C.R.pos u) j) }

def scales (τ : K →+* ℂ) (q : Fin G) (j : Fin (width p n q)) :=
  C.scale d τ q (liftAt p θ q j)

theorem scales_pos (τ : K →+* ℂ) (q : Fin G) (j : Fin (width p n q)) :
    0 < scales p θ C d τ q j := C.scale_pos _ _ _ _

theorem inactive {d : History G σ} (hd : d p = none)
    (u : β) (hu : C.R.pos u = p) (a : α) (j : Fin (width p n (C.R.pos u))) :
    (ledger p θ C d).q u a j = 0 := by
  have hh : d (C.R.pos u) = none := hu.symm ▸ hd
  simp [ledger,Menu.ledger,hh]

theorem nonempty [NeZero n] (q : Fin G) : Nonempty (Fin (width p n q)) := by
  have := NeZero.pos n
  exact ⟨⟨0,by unfold width; split <;> omega⟩⟩

variable [NeZero n]
attribute [local instance] nonempty
open Real

theorem compressed (k : ℕ) (j : Word (width p n)) :
    original (ledger p θ C d) C.r (scales p θ C d) k j =
      original (C.ledger d) C.r (C.scale d) k (fun q => liftAt p θ q (j q)) := by
  simp only [original,units,ledger,size,scales]
  rfl

theorem mean (k : ℕ) :
    (𝔼 j, original (ledger p θ C d) C.r (scales p θ C d) k j) =
      C.offset p k + 𝔼 i, ∑ τ, C.weight τ p (θ i) := by
  let f := fun q (i : Fin (width p n q)) => ∑ τ, C.weight τ q (liftAt p θ q i)
  have hh (q : Fin G) : (𝔼 j : Word (width p n), f q (j q)) = 𝔼 i, f q i :=
    coord_average (m:=width p n) q _
  have hs (q : Fin G) (h : q ≠ p) : (𝔼 i, f q i) = C.baseRate q := by
    refine Fintype.expect_equiv (finCongr (width_off p q h)) _ _ (fun i => ?_)
    simp [f,lift_off p θ q h]
  have hp : (𝔼 i, f p i) = 𝔼 i, ∑ τ, C.weight τ p (θ i) := by
    refine Fintype.expect_equiv (finCongr (width_here p)) _ _ (fun i => ?_)
    simp [f,liftAt]
  simp_rw [compressed,C.original_eq d k]
  rw [expect_add_distrib,expect_const univ_nonempty,expect_sum_comm]
  change _ + ∑ q, (𝔼 j : Word (width p n), f q (j q)) = _
  simp_rw [hh]
  rw [Menu.offset,Menu.slope,← sum_erase_add _ _ (mem_univ p),hp,
    ← sum_erase_add _ C.baseRate (mem_univ p)]
  rw [sum_congr rfl (fun i (hi : i ∈ univ.erase p) => hs i (mem_erase.mp hi).1)]
  ring

theorem bill (k : ℕ) :
    (∑ j, original (ledger p θ C d) C.r (scales p θ C d) k j) / Fintype.card Rows =
      (n:ℝ) * (C.offset p k + 𝔼 i, ∑ τ, C.weight τ p (θ i)) := by
  haveI : Nonempty Rows := ⟨⟨fun _ => t,rfl⟩⟩
  rw [← mean p θ C d k,expect_eq_sum_div_card,card_univ,
    ← Fintype.card_congr (lanes p t),Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have := NeZero.pos n
  field_simp

end
end Erdos137.Calibration.Edge.Half
#print axioms Erdos137.Calibration.Edge.Half.mean
#print axioms Erdos137.Calibration.Edge.Half.bill
