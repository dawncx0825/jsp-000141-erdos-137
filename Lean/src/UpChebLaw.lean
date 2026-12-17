import UpManyBases
import UpChebBands
namespace Erdos137.PrimeSplit
open NumberField Finset Real Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative Erdos137.Up
open NeutralSubstitution (Row Box logBand logBand_lo logBand_hi)
open scoped Classical Topology
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (φ : Gal(E/ℚ)) {t : ℝ} (m : Mesh t)
  (A : ↥m.s → ℕ) (y : Gal(E/F) → E)
  (S : Finset (FinPlace E)) (fl : FinPlace E → Erdos364.Relative.Flag F)
  (d : ℝ)

def target (g : Gal(E/F)) := φ * (g.restrictScalars ℚ)⁻¹

theorem target_inj : Function.Injective (target (F:=F) φ) := by
  intro g g' he
  have hh := inv_injective (mul_left_cancel he : (g.restrictScalars ℚ)⁻¹ =
    (g'.restrictScalars ℚ)⁻¹)
  ext x
  exact DFunLike.congr_fun hh x

def inRange (I D : Band) (p : Nat.Primes) :=
  I.lo ≤ D.lo/p.val ∧ D.hi/p.val < I.hi

theorem range_mono {I D D' : Band} {p : Nat.Primes}
    (h : D' ≤ D) (hi : inRange I D p) : inRange I D' p := by
  obtain ⟨hl,hu⟩ := Band.le_iff.mp h
  exact ⟨hi.1.trans (div_le_div_of_nonneg_right hl (by positivity)),
    (div_le_div_of_nonneg_right hu (by positivity)).trans_lt hi.2⟩

def allowed (D : Band) (x : Row E) : Prop :=
  (∀ v ∈ S, (Neutral.flagBox φ (fl v) D).Contains v x) ∧
  (∀ v ∉ S, Box.std.Contains v x ∨
    ∃ (g : Gal(E/F)) (i : ↥m.s), frob v = target φ g ∧ inRange (m.band i) D v.resPrime ∧
      v.abv (y g) ≤ 1 ∧ (resonance v (y g) (A i)).Contains v x) ∧
  (∀ v : InfinitePlace E, ∀ k, ∀ u : ℝ, D.lo ≤ u → u ≤ D.hi → v (x k) ≤ exp (-(d*u)))

theorem allowed_mono {D D' : Band} {x : Row E} (h : D' ≤ D)
    (hl : allowed φ m A y S fl d D x) : allowed φ m A y S fl d D' x := by
  obtain ⟨ha,hb,hc⟩ := hl
  refine ⟨fun v hv => Neutral.flagBox_mono φ (ha v hv) h,?_,?_⟩
  · intro v hv
    rcases hb v hv with hx|⟨g,i,hg,hi,hv',hx⟩
    · exact Or.inl hx
    · exact Or.inr ⟨g,i,hg,range_mono h hi,hv',hx⟩
  · obtain ⟨h₁,h₂⟩ := Band.le_iff.mp h
    exact fun v k u hu hu' => hc v k u (h₁.trans hu) (hu'.trans h₂)

theorem arch_allowed {Δ η ε u s ρ : ℝ} (hs : 0 < s) (hl : s ≤ u) (hu : u ≤ s*ρ)
    (he : ε ≤ η) (hh : (Δ-η)*(ρ-1) ≤ η-ε) :
    exp (-((Δ-ε)*s)) ≤ exp (-((Δ-η)*u)) := by
  apply exp_le_exp.mpr
  by_cases hd : 0 ≤ Δ-η
  · linarith [mul_le_mul_of_nonneg_left hu hd, mul_le_mul_of_nonneg_right hh hs.le]
  · linarith [mul_le_mul_of_nonpos_left hl (le_of_not_ge hd),mul_le_mul_of_nonneg_right he hs.le]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.allowed_mono
#print axioms Erdos137.PrimeSplit.arch_allowed
#print axioms Erdos137.PrimeSplit.target_inj
