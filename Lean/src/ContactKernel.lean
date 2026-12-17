import ContactBasis

namespace Erdos137.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets Finset
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] (Q : Prism p E)
  {J : Type*} (σ : J → Slot p E) (U V : J → Q.R)

def admitted (s : Finset J) (k : J → ℕ) (x y : Q.R) :=
  ∀ j ∈ s, Q.eta (σ j) ^ k j ∣ U j*x + V j*y

theorem kernel_basis (hi : Function.Injective σ) (hu : ∀ j, Q.ev (σ j) (U j) ≠ 0)
    (s : Finset J) (k : J → ℕ) :
    ∃ M : Columns Q.R, M.det = ∏ j ∈ s, Q.eta (σ j) ^ k j ∧
      ∀ x y, M.spans x y ↔ admitted Q σ U V s k x y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨1,0,0,1⟩,by simp [Columns.det],?_⟩
    intro x y
    simp [Columns.spans,admitted]
  | @insert i s hi' ih =>
    let t := ∏ j ∈ s, Q.eta (σ j) ^ k j
    have hn : Q.ev (σ i) t ≠ 0 := by
      unfold t
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [map_pow]
      exact pow_ne_zero _ (Q.ev_eta_ne (fun h => hi' (hi h ▸ hj)))
    have hh (n : ℕ) : ∃ M : Columns Q.R, M.det = Q.eta (σ i)^n*t ∧
        ∀ x y, M.spans x y ↔ admitted Q σ U V s k x y ∧
          Q.eta (σ i)^n ∣ U i*x+V i*y := by
      induction n with
      | zero =>
        obtain ⟨M,hM,hs⟩ := ih
        exact ⟨M,by simpa [t] using hM,fun x y => by simp [hs]⟩
      | succ n ih =>
        obtain ⟨M,hM,hs⟩ := ih
        have ha := ((hs M.a M.c).mp ⟨1,0,by simp,by simp⟩).2
        have hb := ((hs M.b M.d).mp ⟨0,1,by simp,by simp⟩).2
        obtain ⟨N,hN,hk,⟨H⟩⟩ := prepare Q (σ i) (U i) (V i) n M hM (hu i) hn ha hb
        refine ⟨N.raise (Q.eta (σ i)),?_,?_⟩
        · rw [Columns.det_raise,hN,hM,pow_succ',mul_assoc]
        intro x y
        rw [H.kernel,hk,hs]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,
          fun h => ⟨⟨h.1,(pow_dvd_pow _ (Nat.le_succ n)).trans h.2⟩,h.2⟩⟩
    obtain ⟨M,hM,hs⟩ := hh (k i)
    refine ⟨M,by rw [prod_insert hi']; exact hM,?_⟩
    intro x y
    rw [hs]
    simp only [admitted,forall_mem_insert,and_comm]

end
end Erdos137.Relative
#print axioms Erdos137.Relative.kernel_basis
