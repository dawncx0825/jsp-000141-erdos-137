import ContactEarlier

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Erdos364.Relative
open OAI.NumberTheory.Transcendence.Arith
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- One compatible choice of prisms per rational prime. -/
structure LocalPair (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (p : Nat.Primes) where
  P : Prism p F
  Q : Prism p E
  A : Along (algebraMap F E) P Q
  liftsP : P.Lifts
  liftsQ : Q.Lifts
  along : ∀ t : E →+* E, Nonempty (Along t Q Q)
  comparable : ComparableTeich P
  teich : ∀ m x, A.map (P.teich m x) = Q.teich m x

theorem pair_exists (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois ℚ F] [IsGalois ℚ E] (p : Nat.Primes) : Nonempty (LocalPair F E p) := by
  obtain ⟨P,Q,hP,hQ,hc,_,h,W⟩ := jointComparable p F E
  obtain ⟨A,ht⟩ := h (algebraMap F E)
  exact ⟨⟨P,Q,A,hP,hQ,W,hc,ht⟩⟩

/-- The single selected branch at v. The row lives over F. The congruence
checks the original arithmetic point over E. -/
structure Selected (v : FinPlace E) (D : LocalPair F E v.resPrime)
    (z : Fin 2 → 𝓞 E) (f : Flag F) where
  u : ℕ → ℝ
  b : ℕ → ℝ
  row : ∀ (m : ℕ) (χ : ℂ_[v.resPrime]) (x : ℝ), 0 ≤ x → ‖χ‖ = exp (-x) →
    ∃ (y : ℂ_[v.resPrime])
      (B : ShiftedJet D.P (m,(emb v 1).comp (algebraMap F E)) f.c f.d x),
      0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ B.L = -log ‖y‖ + x/2 ∧
      B.U = D.P.teich m y * D.P.teich m χ ∧ B.Realizes (u m) (b m) ∧
      D.Q.eta (m,emb v 1)^2 ∣ D.Q.teich m y * D.Q.of (f.coldVal z) -
        D.Q.of (f.hotVal z) * D.A.map (B.V + D.P.eta (m,(emb v 1).comp (algebraMap F E)) * B.Z) ∧
      ∀ τ : E →+* ℂ_[v.resPrime], τ.comp (algebraMap F E) = (emb v 1).comp (algebraMap F E) →
      ∀ a b : 𝓞 E, τ b = τ a * emb v 1 (f.slope (fun j => (z j:E))) →
        D.Q.eta (m,τ)^2 ∣ D.Q.teich m y * D.Q.of b -
          D.Q.of a * D.A.map (B.V + D.P.eta (m,(emb v 1).comp (algebraMap F E)) * B.Z)

variable {v : FinPlace E} {D : LocalPair F E v.resPrime} {z : Fin 2 → 𝓞 E} {f : Flag F}

def Selected.volume (S : Selected v D z f) :=
  foldedVolume v.resPrime.val S.u S.b f.w

def LocalPair.contact (D : LocalPair F E v.resPrime) (v' : E →+* ℂ_[v.resPrime]) :=
  Mixed.prismContact D.P (v'.comp (algebraMap F E))

theorem selected_local (D : LocalPair F E v.resPrime) {r : 𝓞 F}
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2)
    (hf : f.Fits r v (fun j => (z j:E))) :
    ∃ S : Selected v D z f, pivotVolume f.c f.d f.w ≤ S.volume ∧
      D.contact (emb v 1) ≤ Mixed.contact v.resPrime.val := by
  obtain ⟨u,b,hg,hrow⟩ := mixedVolume D.A (emb v 1) f D.comparable D.teich hr hF
    (Input.initial_place v) z hf
  exact ⟨⟨u,b,hrow⟩,hg,Mixed.prismContact_le D.P _ r hr⟩

theorem selected_family [IsGalois ℚ E] {r : 𝓞 F}
    (hr : r^2 = 3) (hF : Module.finrank ℚ F = 2) (q : E) (flags : FinPlace E → Flag F)
    (hf : ∀ x : Fin 2 → E, x 0 ≠ 0 → x 1 = x 0*q → ∀ v, (flags v).Fits r v x) :
    ∃ (z : Fin 2 → 𝓞 E) (D : ∀ p, LocalPair F E p)
      (S : ∀ v : FinPlace E, Selected v (D v.resPrime) z (flags v)),
      (z 0:E) ≠ 0 ∧ (z 1:E) = (z 0:E)*q ∧
      ∀ v, pivotVolume (flags v).c (flags v).d (flags v).w ≤ (S v).volume ∧
        (D v.resPrime).contact (emb v 1) ≤ Mixed.contact v.resPrime.val := by
  let : Algebra.IsQuadraticExtension ℚ F :=
    { toFree := inferInstance, finrank_eq_two' := hF }
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 E) q
  have h0 : (b:E) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr
    (nonZeroDivisors.ne_zero hb)
  have h1 : (a:E) = (b:E)*q := by
    rw [mul_comm]
    exact (div_eq_iff h0).mp he
  let z : Fin 2 → 𝓞 E := ![b,a]
  let D := fun p => Classical.choice (pair_exists F E p)
  choose S h using fun v => selected_local (z:=z) (D v.resPrime) hr hF
    (hf (fun j => (z j:E)) h0 h1 v)
  exact ⟨z,D,S,h0,h1,h⟩

end
end Erdos137.Relative
#print axioms Erdos137.Relative.selected_family
