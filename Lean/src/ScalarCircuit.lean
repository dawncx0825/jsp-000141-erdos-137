import ScalarEnergy

/- Splitting an arbitrary selected line of a common flag, even when
other lines have already been set aside. This is needed to put each
surplus line of a source through a sink of its own. -/
namespace Erdos137.Scalar
open Module Submodule LinearMap
noncomputable section
variable {K V U S : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup U] [Module K U]

theorem Route.focus {L : S → Submodule K U} {A B : Submodule K U}
    {fs : List (U →ₗ[K] V)} (xs ys : List (S → Submodule K V)) (T : S → Submodule K V)
    (h : Route L A B fs (xs ++ T :: ys)) :
    ∃ (M : Submodule K U) (f : U →ₗ[K] V) (gs hs : List (U →ₗ[K] V)),
      fs = gs ++ f :: hs ∧ (∀ v, ∃ x ∈ M, f x = v) ∧
      (∀ s, (M ⊓ L s).map f = T s) ∧ Route L A M gs xs ∧
      Route L (M ⊓ ker f) B hs ys := by
  induction xs generalizing A fs with
  | nil =>
    cases h with
    | cons f h hB hX tail =>
      rw [← hB] at tail
      exact ⟨_,f,[],_,rfl,h,hX,.nil _,tail⟩
  | cons T' xs ih =>
    cases h with
    | cons g h hB hX tail =>
      obtain ⟨M,f,gs,hs,hfs,ho,he,hl,hr⟩ := ih tail
      rw [hfs]
      exact ⟨M,f,g::gs,hs,rfl,ho,he,.cons _ h hB hX hl,hr⟩

namespace Sink
def scalar (K : Type) [Field K] (q : S → ℕ) (x : S × ℕ) : Submodule K K :=
  if x.2 ≤ q x.1 then ⊤ else ⊥

theorem scalar_max (p q : S → ℕ) (x : S × ℕ) :
    scalar K p x ⊔ scalar K q x = scalar K (p ⊔ q) x := by
  simp only [scalar,Pi.sup_apply,le_max_iff]
  split_ifs <;> simp_all
  omega

theorem scalar_min (p q : S → ℕ) (x : S × ℕ) :
    scalar K p x ⊓ scalar K q x = scalar K (p ⊓ q) x := by
  simp only [scalar,Pi.inf_apply,le_min_iff]
  split_ifs <;> simp_all

/-- Every input packet has an individual coordinate. Each output line
is a successive one-dimensional subquotient. -/
structure Circuit (K S : Type) [Field K] (xs ys : List (S → ℕ)) (n : ℕ) where
  U : Type
  [addU : AddCommGroup U]
  [moduleU : Module K U]
  [finiteU : FiniteDimensional K U]
  L : S × ℕ → Submodule K U
  a : List (U →ₗ[K] K)
  b : List (U →ₗ[K] K)
  card : a.length = xs.length
  direct : ∀ s x, x ∈ L s ↔ ∀ p ∈ a.zip xs, p.1 x ∈ scalar K p.2 s
  input : Route L ⊤ ⊥ a (xs.map (scalar K))
  output : Route L ⊤ ⊥ b (ys.map (scalar K))
  bound : ∀ (e : Energy K) (x : U), Chain.work e b x ≤ 4^n*Chain.work e a x

attribute [instance] Circuit.addU Circuit.moduleU Circuit.finiteU

namespace Circuit
theorem start (p : S → ℕ) : Nonempty (Circuit K S [p] [p] 0) := by
  have hr := (Chain.device_start (scalar K p)).route
  rw [Chain.output_start] at hr
  exact ⟨{ U := K
           L := scalar K p
           a := [LinearMap.id]
           b := [LinearMap.id]
           card := rfl
           direct := by simp
           input := hr
           output := hr
           bound := by simp }⟩

theorem insert {ts xs ys : List (S → ℕ)} {p : S → ℕ} {n : ℕ}
    (h : Nonempty (Circuit K S ts (xs ++ p :: ys) n)) (q : S → ℕ) :
    Nonempty (Circuit K S (ts ++ [q]) (xs ++ (p ⊔ q) :: (p ⊓ q) :: ys) (n+1)) := by
  obtain ⟨D⟩ := h
  have hr := D.output
  rw [List.map_append,List.map_cons] at hr
  obtain ⟨M,f,gs,hs,hfs,ho,he,hl,ht⟩ := Route.focus _ _ _ hr
  let A : Chain K K (S × ℕ) := {
    U := D.U, P := M, read := f, onto := ho, input := D.L }
  have hp : A.Device gs hs (xs.map (scalar K)) (ys.map (scalar K)) := ⟨hl,ht⟩
  have hr' := (hp.lower (scalar K q)).route
  have hA : A.output = scalar K p := funext he
  have hmain : (A.lower (scalar K q)).output = scalar K (p ⊓ q) := by
    funext s
    rw [Chain.output_lower,hA,scalar_min]
  have haux : Chain.residue A.output (false,scalar K q) = scalar K (p ⊔ q) := by
    rw [hA]
    exact funext (scalar_max p q)
  rw [hmain,haux,List.append_assoc,List.singleton_append] at hr'
  have hin := Chain.incoming D.input (scalar K q)
  refine ⟨{ U := D.U × K
            L := fun s => (D.L s).prod (scalar K q s)
            a := Chain.carry D.a ++ [LinearMap.snd K D.U K]
            b := ((Chain.carry gs ++ [f.coprod (-LinearMap.id)]) ++
              f.comp (LinearMap.fst K D.U K) :: Chain.carry hs)
            card := by simp [Chain.carry,D.card]
            direct := ?_
            input := by rw [List.map_append,List.map_singleton]; exact hin
            output := by rw [List.map_append,List.map_cons,List.map_cons]; exact hr'
            bound := ?_ }⟩
  · intro s
    rintro ⟨x,y⟩
    rw [List.zip_append (show (Chain.carry D.a).length = ts.length by simp [Chain.carry,D.card])]
    simp only [Chain.carry,List.zip_map_left,List.forall_mem_append,List.forall_mem_map]
    simp [D.direct]
  intro e x
  obtain ⟨x,y⟩ := x
  have hz := D.bound e x
  rw [hfs] at hz
  rw [Chain.work_append e (Chain.carry D.a),Chain.work_carry,Chain.work_cons,
    Chain.work_nil,add_zero,LinearMap.snd_apply,pow_succ]
  have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n))
    (e.nonneg y)
  linarith only [hn,hz,Chain.lower_norm e gs hs f x y]

end Circuit
end Sink
end
end Erdos137.Scalar
