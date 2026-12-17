import UpChebEdgeIdentity
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar Real
open scoped Classical BigOperators
noncomputable section

variable {K α β σ Λ : Type} [Field K] [NumberField K] {G n : ℕ}
local notation "wd" => (fun _ : Fin G => n)

/-- One physical ledger, with the same slots for every choice of history.
The base log size still includes the permanent deduction on reserve letters. -/
structure Menu (K α β σ : Type) [Field K] [NumberField K] (G n : ℕ) where
  R : Ledger K (Fin G) α β (fun _ => n)
  N : ℕ
  ask : β → σ → α → Fin n → ℕ
  cap : ∀ u ∈ R.U, ∀ s, ∀ a ∈ R.slots u, ∀ l, ask u s a l ≤ N
  weight : (K →+* ℂ) → Fin G → Fin n → ℝ
  r : (K →+* ℂ) → ℝ
  pos : ∀ τ, 0 < r τ

namespace Menu
variable (C : Menu K α β σ G n) (d : History G σ)

def ledger : Ledger K (Fin G) α β wd :=
  {C.R with q := fun u => (d (C.R.pos u)).elim 0 (C.ask u)}

theorem order (u : β) (hu : u ∈ (C.ledger d).U) (a : α) (ha : a ∈ (C.ledger d).slots u)
    (l : Fin n) : (C.ledger d).q u a l ≤ C.N := by
  change (d (C.R.pos u)).elim 0 (C.ask u) a l ≤ _
  cases d (C.R.pos u) with
  | none => exact Nat.zero_le _
  | some s => exact C.cap u hu s a ha l

theorem active (p : Fin G) (s : σ) (u : β) (hu : C.R.pos u = p) :
    (C.ledger (Function.update d p (some s))).q u = C.ask u s := by
  simp [ledger,hu]

def credit (p : Fin G) (j : Fin n) :=
  ∑ u ∈ C.R.U, if C.R.pos u = p then
    ∑ a ∈ C.R.slots u, ((C.ledger d).q u a j:ℝ) * (C.R.D u a).len else 0

def scale (τ : K →+* ℂ) (p : Fin G) (j : Fin n) :=
  exp (C.weight τ p j + C.credit d p j / Module.finrank ℚ K)

theorem scale_pos (τ : K →+* ℂ) (p : Fin G) (j : Fin n) :
    0 < C.scale d τ p j := exp_pos _

variable (M : Fin G → Factor K n) (p : Fin G)

theorem jet_credit (hm : M p = 1) (j : Fin n) :
    localJet (m:=wd) M (C.ledger d) C.N p j = C.credit d p j := by
  unfold localJet credit
  refine sum_congr rfl fun u hu => ?_
  by_cases h : C.R.pos u = p
  · subst p
    simp only [ledger,dite_true,ite_true,Fin.cast_refl]
    refine sum_congr rfl fun a ha => ?_
    rw [hm]
    exact congrArg (· * (C.R.D u a).len) (pivot_one (K:=K) _ C.N (C.order d u hu a ha) j)
  simp [ledger,h]

theorem rate_one (hm : M p = 1) (j : Fin n) :
    localRate (m:=wd) M (C.ledger d) C.N (C.scale d) p j = ∑ τ, C.weight τ p j := by
  unfold localRate
  rw [C.jet_credit d M p hm]
  simp_rw [fun τ => gamma_one M (C.scale d) τ p hm (C.scale_pos d τ p) j,
    scale,log_exp]
  rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=K)).ne'),add_sub_cancel_right]

theorem jet_local (d' : History G σ) (he : d p = d' p) (j : Fin n) :
    localJet (m:=wd) M (C.ledger d) C.N p j =
      localJet (m:=wd) M (C.ledger d') C.N p j := by
  unfold localJet
  refine sum_congr rfl fun u _ => ?_
  by_cases h : C.R.pos u = p
  · simp [ledger,h,he]
  simp [ledger,h]

theorem rate_local (d' : History G σ) (he : d p = d' p) (j : Fin n) :
    localRate (m:=wd) M (C.ledger d) C.N (C.scale d) p j =
      localRate (m:=wd) M (C.ledger d') C.N (C.scale d') p j := by
  have hs (τ) : C.scale d τ p = C.scale d' τ p := by
    funext a
    unfold scale
    rw [← C.jet_credit d (fun _ => 1) p rfl,← C.jet_credit d' (fun _ => 1) p rfl,
        C.jet_local d (fun _ => 1) p d' he]
  unfold localRate
  rw [C.jet_local d M p d' he]
  simp only [gamma,fronts,hs]

def rates (k : Λ → ℕ) (x : State K σ G n) (l : Λ) :=
  expected (m:=wd) x.mat (C.ledger x.history) C.N C.r (C.scale x.history) (k l)

theorem rates_basal (k : Λ → ℕ) {i : ℕ} {B H : ℝ} {x : State K σ G n}
    (hx : Valid B H i x) (hp : p.val = i) (s : σ) :
    C.rates k (x.basal p s) = C.rates k x := by
  funext l j
  unfold rates
  rw [separate_rates,separate_rates]
  refine congrArg (_ + ·) (sum_congr rfl fun q _ => ?_)
  by_cases h : q = p
  · subst q
    have hm := (hx.fresh p hp.ge).1
    exact (C.rate_one _ _ _ hm _).trans (C.rate_one _ _ _ hm _).symm
  exact C.rate_local _ x.mat q _ (Function.update_of_ne h ..) _

end Menu
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Menu.rates_basal
