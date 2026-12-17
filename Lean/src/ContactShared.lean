import ContactPrior
import ContactOlder

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative Finset Module Scalar
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {P : Prism p F} {i : Slot p F} {c d x u b : ℝ}

theorem ShiftedJet.replace (B : ShiftedJet P i c d x)
    (hB : B.Realizes u b) (hc : ComparableTeich P) (U : P.R)
    (hu : P.isTeich U) (hn : P.ev i U = P.ev i B.U) :
    ∃ C : ShiftedJet P i c d x, C.U = U ∧ C.L = B.L ∧ C.V = B.V ∧ C.Z = B.Z ∧
      C.Realizes u b := by
  let C : ShiftedJet P i c d x :=
    ⟨U,B.V,B.Z,B.L,hu,B.teichV,by rw [hn,B.normU],B.normV,B.normZ⟩
  have h1 := hB.1.unique B.first_exact
  have h2 := hB.2.unique (B.second_exact hc)
  have he : rowNorm P i C.U C.V = rowNorm P i B.U B.V := by
    simp only [rowNorm,C,hn]
  refine ⟨C,rfl,rfl,rfl,rfl,?_⟩
  unfold Realizes
  rw [show C.L = B.L by rfl,h1,h2,← he,← hn]
  exact ⟨C.first_exact,C.second_exact hc⟩

variable {v : FinPlace E} {D : LocalPair F E v.resPrime}
  {z : Fin 2 → 𝓞 E} {f : Flag F} (S : Selected v D z f)
  (χ : ℂ_[v.resPrime]) (w : ℝ)

/-- A single Teichmüller multiplier works simultaneously at all shifts.
A new lift of the same value at each shift would not suffice modulo eta². -/
structure Wave (m : ℕ) where
  y : ℂ_[v.resPrime]
  B : ShiftedJet D.P (m,(emb v 1).comp (algebraMap F E)) f.c f.d (w * v.resPrime.val^m)
  hy : 0 < ‖y‖ ∧ ‖y‖ ≤ 1
  norm : B.L = -log ‖y‖ + w * v.resPrime.val^m/2
  coeff : B.U = D.P.teich m y * D.P.teich 0 χ
  real : B.Realizes (S.u m) (S.b m)
  congr : ∀ τ : E →+* ℂ_[v.resPrime], τ.comp (algebraMap F E) = (emb v 1).comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * emb v 1 (f.slope (fun j => (z j:E))) →
        D.Q.eta (m,τ)^2 ∣ D.Q.teich m y * D.Q.of b - D.Q.of a * D.A.map
          (B.V + D.P.eta (m,(emb v 1).comp (algebraMap F E)) * B.Z)

theorem shared_exists (hw : 0 ≤ w) (hχ : ‖χ‖ = exp (-w)) (m : ℕ) :
    Nonempty (Wave S χ w m) := by
  let φ := (emb v 1).comp (algebraMap F E)
  have hχ' : ‖χ‖ ≤ 1 := by rw [hχ]; exact exp_le_one_iff.mpr (by linarith)
  let a := χ ^ (v.resPrime.val ^ m)
  have he : ‖a‖ = exp (-(w * v.resPrime.val^m)) := by
    unfold a
    rw [norm_pow,hχ,← exp_nat_mul,Nat.cast_pow,mul_neg,mul_comm]
  obtain ⟨y,B,hy,hy',hL,hU,hB,_,hg⟩ := S.row m a _ (by positivity) he
  have h : D.P.ev (m,φ) (D.P.teich m y * D.P.teich 0 χ) = D.P.ev (m,φ) B.U := by
    rw [hU,map_mul,map_mul,D.P.ev_teich m φ a (he.le.trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
    have e := D.P.teich_consistent (D.P.isTeich_teich 0 χ) 0 m φ φ
    rw [zero_add,D.P.ev_teich 0 φ χ hχ'] at e
    rw [e]
  obtain ⟨C,hC,hL',hV,hZ,hR⟩ := B.replace hB D.comparable _
    (D.P.teich_mul (D.P.isTeich_teich ..) (D.P.isTeich_teich ..)) h
  refine ⟨⟨y,C,⟨hy,hy'⟩,hL'.trans hL,hC,hR,?_⟩⟩
  rw [hV,hZ]
  exact hg

end
end Erdos137.Relative
#print axioms Erdos137.Relative.shared_exists
