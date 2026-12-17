import ScalarEnergy
import ScalarResidue

/- A norm-controlled common flag, with the actual projections on both
sides and a single predicate for allowed auxiliary inputs and outputs. -/
namespace Erdos137.Scalar.Chain
open Module LinearMap
noncomputable section
variable {K V S : Type} [Field K] [AddCommGroup V] [Module K V]

def Powered (A : Chain K V S) (L : S → Submodule K V) (G : (S → Submodule K V) → Prop) : Prop :=
  ∃ (us fs gs : List (A.U →ₗ[K] V)) (ts xs ys : List (S → Submodule K V)),
    Route A.input ⊤ ⊥ us (L :: ts) ∧ A.Device fs gs xs ys ∧
    (∀ T ∈ ts, G T) ∧ (∀ T ∈ xs ++ ys, G T) ∧
    ∀ (e : Energy V) (x : A.U),
      work e (fs ++ A.read :: gs) x ≤ 4^(xs.length + ys.length)*work e us x

variable [FiniteDimensional K V]

theorem powered_start (G : (S → Submodule K V) → Prop) (L : S → Submodule K V) :
    (start L).Powered L G := by
  refine ⟨[LinearMap.id],[],[],[],[],[],?_,device_start L,by simp,by simp,?_⟩
  · change Route L ⊤ ⊥ [LinearMap.id] [L]
    refine .cons _ (fun v => ⟨v,Submodule.mem_top,rfl⟩) ?_ ?_ (.nil _)
    · simp
    · intro s
      rw [top_inf_eq,Submodule.map_id]
  · intro e x
    change work e [LinearMap.id] x ≤ (4:ℝ)^(0+0)*work e [LinearMap.id] x
    simp

variable {A : Chain K V S} {L : S → Submodule K V} {G : (S → Submodule K V) → Prop}

private theorem grow (x y t z : ℝ) (n : ℕ) (ht : 0 ≤ t)
    (hx : x ≤ 4*(y+t)) (hy : y ≤ 4^n*z) :
    x ≤ 4^(n+1)*(z+t) := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n)) ht
  rw [pow_succ]
  linarith

theorem Powered.step (h : A.Powered L G) (u : Bool × (S → Submodule K V))
    (hu : G (residue A.output u)) (hd : G u.2) :
    (A.step u).Powered L G := by
  obtain ⟨us,fs,gs,ts,xs,ys,hi,hc,ht,hg,hn⟩ := h
  rcases u with ⟨b,M⟩
  have hts : ∀ T ∈ ts ++ [M], G T := by
    intro T hT
    simp only [List.mem_append,List.mem_singleton] at hT
    rcases hT with h|rfl
    · exact ht T h
    · exact hd
  cases b
  · refine ⟨_,_,_,_,_,_,incoming hi M,hc.lower M,hts,?_,?_⟩
    · intro T hT
      simp only [List.mem_append,List.mem_singleton] at hT
      rcases hT with (h|rfl)|h
      · exact hg T (by simp [h])
      · exact hu
      · exact hg T (by simp [h])
    · intro e
      rintro ⟨x,y⟩
      change work e ((carry fs ++ [A.read.coprod (-LinearMap.id)]) ++
        A.read.comp (fst K A.U V) :: carry gs) (x,y) ≤
        4^((xs ++ [_]).length + ys.length) * work e (carry us ++ [snd K A.U V]) (x,y)
      rw [List.length_append,List.length_singleton,add_right_comm xs.length 1 ys.length,
        work_append e (carry us),work_carry,work_cons,work_nil,add_zero,snd_apply]
      exact grow _ _ _ _ _ (e.nonneg y) (lower_norm e fs gs A.read x y) (hn e x)
  · refine ⟨_,_,_,_,_,_,incoming hi M,hc.raise M,hts,?_,?_⟩
    · intro T hT
      simp only [List.mem_append,List.mem_cons] at hT
      rcases hT with h|rfl|h
      · exact hg T (by simp [h])
      · exact hu
      · exact hg T (by simp [h])
    · intro e
      rintro ⟨x,y⟩
      change work e (carry fs ++ (A.read.coprod LinearMap.id) :: snd K A.U V :: carry gs) (x,y) ≤
        4^(xs.length + (_ :: ys).length) * work e (carry us ++ [snd K A.U V]) (x,y)
      rw [List.length_cons,← add_assoc xs.length ys.length 1,
        work_append e (carry us),work_carry,work_cons,work_nil,add_zero,snd_apply]
      exact grow _ _ _ _ _ (e.nonneg y) (raise_norm e fs gs A.read x y) (hn e x)

end
end Erdos137.Scalar.Chain
