import ScalarFrameCoordinate
import ScalarFrameFee

namespace Erdos137.Scalar.Frame
open Module NumberField Matrix Finset Filter Topology Sink Setting
open scoped Classical
noncomputable section
variable {E : Type} [Field E] {n h : ℕ}

structure Piece (E : Type) [Field E] (n : ℕ) where
  R : Matrix (Fin (n+1)) (Fin (n+1)) E
  det : R.det ≠ 0
  q : Fin (n+1) → ℕ

namespace Piece
variable (a b : Piece E n)

def vectors (h : ℕ) (i : Live a.q h) := a.R i.val
def level (h : ℕ) := Submodule.span E (Set.range (a.vectors h))

theorem basis (h : ℕ) : LinearIndependent E (a.vectors h) :=
  (Matrix.linearIndependent_rows_of_det_ne_zero a.det).comp _ Subtype.val_injective

structure Rebase (h : ℕ) where
  e : Live a.q h ≃ Live b.q h
  M : Matrix (Live a.q h) (Live a.q h) E
  det : M.det ≠ 0
  change : ∀ i, ∑ j, M i j • a.vectors h j = b.vectors h (e i)

theorem rebase {h : ℕ} (he : a.level h = b.level h) : Nonempty (a.Rebase b h) := by
  obtain ⟨e,M,hd,hM⟩ := level_basis_change _ _ (a.basis h) (b.basis h) he
  exact ⟨e,M,hd,hM⟩

variable [NumberField E] (B : Meter E n) (hb : ∀ v, (B v).det ≠ 0)

def amount (v : InfinitePlace E) (h : ℕ) :=
  logVol ((evaluate v (normEquiv (B v) (hb v))) ∘ a.vectors h)

variable {a b}
theorem Rebase.fee (z : a.Rebase b h) (v : InfinitePlace E) :
    Real.log ‖v.embedding z.M.det‖ = b.amount B hb v h - a.amount B hb v h :=
  fee_change v _ (hb v) a.R a.det _ Subtype.val_injective _ z.e _ z.det z.change

end Piece

variable [NumberField E] {N : ℕ} {S C X : Type} {T : ℕ → Request S C X}
    {B : Meter E (2*N)} {hb : ∀ v, (B v).det ≠ 0}
    {ts : List (Row E S N)} (R : Rack ts T B hb)

def rackPiece (l : ℕ) (s : S) (j : Fin ts.length) : Piece E (2*N) where
  R := (R j).R l
  det := (R j).det l
  q i := (T (j.val*(2*N+1)+i.val)).orderAt s

theorem rackPiece_level (l : ℕ) (s : S) (j : Fin ts.length) (h : ℕ) :
    (rackPiece R l s j).level h = ts.get j (s,h) := ((R j).flag l s h).1

def principal (S : Type) (A : S → Matrix (Fin 2) (Fin 2) E) (ha : ∀ s, (A s).det ≠ 0)
    (q : S → Fin (n+1) → ℕ) (s : S) : Piece E n where
  R := rho n (A s)
  det := by rw [rho_det]; exact pow_ne_zero _ (ha s)
  q := q s

end
end Erdos137.Scalar.Frame
