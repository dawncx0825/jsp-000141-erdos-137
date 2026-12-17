import UpJetRateMesh

namespace Erdos137.Calibration
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal
open Erdos137.Scalar.Frame
open scoped Classical
noncomputable section
variable {t : ℝ} (d : Mesh t) {E P β : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {w : P → ℕ} (U : Finset β) (pos : β → P) (shift : β → ℕ)
  (C : β → Band) (B : Band)
  (hb : ∀ k ∈ U, C k ≤ B)
  (hs : (U : Set β).Pairwise fun k l => Disjoint (C k : Set ℝ) (C l : Set ℝ))
  (ht : ∀ k ∈ U, (C k).lo * t ≤ (C k).hi)
  (q : ∀ k, Gal(E/ℚ) × ↥d.s → Fin (w (pos k)) → ℕ)

theorem cell_inside (C : Band) (ht : C.lo * t ≤ C.hi) (x : ↥d.s) :
    (d.band x).scale C.lo C.pos ≤ C := by
  rw [Band.le_iff,Band.lo_scale,Band.hi_scale]
  exact ⟨le_mul_of_one_le_right C.pos.le (d.ge _ x.property),
    (mul_le_mul_of_nonneg_left (d.top _ x.property) C.pos.le).trans ht⟩

theorem cell_apart (C : Band) {x y : ↥d.s} (h : x ≠ y) :
    Disjoint ((d.band x).scale C.lo C.pos : Set ℝ) ((d.band y).scale C.lo C.pos : Set ℝ) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  have hx' := (Band.mem_scale _ _ _).mp hx
  have hy' := (Band.mem_scale _ _ _).mp hy
  rcases d.separation h with h|h
  · exact (hx'.2.trans_le (h.trans hy'.1)).false
  exact (hy'.2.trans_le (h.trans hx'.1)).false

/-- One full mesh in every cluster. Columns of order zero can be
retained in inactive clusters without any change of indexing. -/
def meshLedger : Ledger E P (Gal(E/ℚ) × ↥d.s) β w where
  U := U
  cluster := C
  envelope := B
  bound := hb
  sep := hs
  slots _ := univ
  pos := pos
  D k a := (d.band a.2).scale (C k).lo (C k).pos
  inside k hk a _ := cell_inside d _ (ht k hk) _
  τ _ a := a.1⁻¹
  apart := by
    intro k _ a _ b _ hne he
    exact cell_apart d _ (fun h => hne (Prod.ext (inv_injective he) h))
  shift := shift
  q := q

set_option quotPrecheck false
local notation "R₀" => meshLedger d U pos shift C B hb hs ht q
theorem meshLedger_len (k : β) (a : Gal(E/ℚ) × ↥d.s) :
    ((R₀).D k a).len = (d.band a.2).len :=
  Band.len_scale _ _ (C k).pos

theorem meshLedger_physical (p : Nat.Primes) (k : β) (a : Gal(E/ℚ) × ↥d.s)
    {κ : ℝ} (hk : 0 < κ) (he : (p.val:ℝ)^(shift k) * (C k).lo = κ) :
    Cold.physical p ((R₀).shift k) ((R₀).D k a) = (d.band a.2).scale κ hk := by
  simp only [Cold.physical,meshLedger,Band.scale_scale]
  subst κ
  rfl

theorem meshLedger_sound [Fintype P] [DecidableEq P]
    (M : ∀ i, Matrix (Fin (w i)) (Fin (w i)) (𝓞 E)) (N : ℕ)
    {v : OAI.NumberTheory.Transcendence.Arith.FinPlace E} {b : ℝ}
    (hm : ∀ i, IsUnit (M i)) (h : 1 ≤ b)
    (hsmall : ∀ i k (σ : E →ₐ[ℚ] ℂ) l, ‖σ (M i k l:E)‖ ≤ b)
    (hp : ∀ i, (2*b)^(3^(w i)*Module.finrank ℚ E) < v.resPrime.val)
    (hd : v.abv (discr E) = 1) (hshort : B.hi ≤ v.resPrime.val * B.lo)
    (hq : ∀ k ∈ U, ∀ a j, q k a j ≤ N) : Sound M R₀ N v b :=
  ⟨hm,h,hsmall,hp,hd,hshort,fun k hk a _ => hq k hk a⟩

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.meshLedger_len
#print axioms Erdos137.Calibration.meshLedger_physical
#print axioms Erdos137.Calibration.meshLedger_sound

