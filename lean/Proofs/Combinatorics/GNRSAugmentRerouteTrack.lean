import Proofs.Combinatorics.GNRSAugmentRerouteSplice
import Proofs.Combinatorics.GNRSAugmentBasic

/-!
# Preserving the color of a major endpoint

This is the single-path step of KTW, `lem:indMcDonalds` in
`secSpaths.tex`. When the fresh terminal has the color of the old
major endpoint, keep the old minor endpoint. For any other color
keep the old major endpoint. The distinguished color of the path
therefore remains unchanged in both cases.
-/

noncomputable section
open scoped Classical
namespace GNRS.Augment
open SimpleGraph Disc

variable {V I J C : Type*} {G : SimpleGraph V} {X Y : Set V}
  {Q : I → Set V} {major minor : I → V} {A : J → Set V} {start : J → V}
  {color : V → C} {i : I} {j : J}

namespace Reroute

/-- Keep the chargeable simple path as well as its terminal data.
The allowed set is fixed separately for each index. -/
structure Track (G : SimpleGraph V) (X : Set V) (color : V → C) (tag : C)
    (allowed : Set V) where
  a : V
  b : V
  path : List V
  line : Line G a b path
  ends : nodes path ∩ X = {a,b}
  sub : nodes path ⊆ allowed
  fixed : color a = tag
  diff : color a ≠ color b

/-- Exact terminal specification for a path with known ends. -/
lemma ends_of {a b : V} {P : List V} (p : Line G a b P) (ha : a ∈ X) (hb : b ∈ X)
    (test : ∀ v ∈ P, v ∈ X → v = a ∨ v = b) : nodes P ∩ X = {a,b} := by
  refine Set.Subset.antisymm (fun v h => test v h.1 h.2) ?_
  rintro v (e | e)
  · exact (show v = a from e).symm ▸ (show a ∈ nodes P ∩ X from ⟨p.start,ha⟩)
  · exact (show v = b from e).symm ▸ (show b ∈ nodes P ∩ X from ⟨p.finish,hb⟩)

/-- Every initial reserve admits a track with the original endpoints. -/
lemma initial (P : Pairs G X Q major minor) (A : J → Set V)
    (color : V → C) (diff : ∀ i, color (major i) ≠ color (minor i)) (i : I) :
    ∃ t : Track G X color (color (major i)) (Q i ∪ ⋃ j, A j), nodes t.path ⊆ Q i := by
  obtain ⟨L,line,sub⟩ := (Via.along (P.conn i) Set.Subset.rfl
    (P.major_mem i) (P.minor_mem i)).line
  have ends := ends_of line (P.major_in i) (P.minor_in i) fun _ h => P.terminal (sub h)
  let t : Track G X color (color (major i)) (Q i ∪ ⋃ j, A j) :=
    ⟨_,_,L,line,ends,fun _ h => .inl (sub h),rfl,diff i⟩
  exact ⟨t,sub⟩


variable {P L : List V} {a b z : V}

/-- Replace the second endpoint. All vertices already on the first
part of the path remain eligible because the discarded end is lost.
The new part meets the terminal set only at the arm's start. -/
lemma replace_end (R : Arms G X Y A start) (p : Line G a b P)
    (ends : nodes P ∩ X = {a,b}) (fresh : start j ∉ P)
    (hz : z ∈ P) (tail : Line G z (start j) (z :: L)) (inside : nodes (z :: L) ⊆ A j)
    (free : Disjoint (nodes P) (nodes L)) :
    ∃ T, Line G a (start j) T ∧ nodes T ∩ X = {a,start j} ∧
      nodes T ⊆ nodes P ∪ nodes L ∧ cost A T < cost A P := by
  have ha : a ∈ X := (show a ∈ nodes P ∩ X by rw [ends]; simp).2
  have hb : b ∈ X := (show b ∈ nodes P ∩ X by rw [ends]; simp).2
  have outside : b ∉ A j := fun h => fresh ((R.terminal h hb) ▸ p.finish)
  obtain ⟨T,q,sub,off,lt⟩ := splice p hz tail R.disjoint free inside outside
  refine ⟨T,q,ends_of q ha (R.start_in j) ?_,sub,lt⟩
  intro v hv hx
  rcases sub hv with old | new
  · have h : v ∈ nodes P ∩ X := ⟨old,hx⟩
    rw [ends,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    exact .inl (h.resolve_right (fun e => off (e ▸ hv)))
  exact .inr (R.terminal (inside (List.mem_cons_of_mem _ new)) hx)


/-- A fresh terminal of the distinguished color becomes the new major
endpoint. Every other fresh terminal becomes the minor endpoint. -/
theorem Track.improve {tag : C} {S : Set V} (t : Track G X color tag S)
    (R : Arms G X Y A start) (allowed : A j ⊆ S) (fresh : start j ∉ t.path)
    (hz : z ∈ t.path) (tail : Line G z (start j) (z :: L)) (inside : nodes (z :: L) ⊆ A j)
    (free : Disjoint (nodes t.path) (nodes L)) :
    ∃ w : Track G X color tag S, nodes w.path ⊆ nodes t.path ∪ nodes L ∧
      cost A w.path < cost A t.path := by
  have sub : nodes t.path ∪ nodes L ⊆ S :=
    Set.union_subset t.sub (fun _ h => allowed (inside (List.mem_cons_of_mem _ h)))
  by_cases eq : color (start j) = color t.a
  · obtain ⟨T,q,ends,small,lt⟩ := replace_end R t.line.reverse
      (by rw [nodes_reverse,t.ends,Set.pair_comm]) (by simpa using fresh)
      (List.mem_reverse.mpr hz) tail inside (by rwa [nodes_reverse])
    rw [nodes_reverse] at small
    rw [reverse] at lt
    let w : Track G X color tag S :=
      ⟨_,_,T.reverse,q.reverse,by rw [nodes_reverse,ends,Set.pair_comm],
        by rw [nodes_reverse]; exact small.trans sub,
        eq.trans t.fixed,eq ▸ t.diff⟩
    refine ⟨w,?_,?_⟩
    · exact (nodes_reverse (L := T)).le.trans small
    exact (reverse A T).trans_lt lt
  obtain ⟨T,q,ends,small,lt⟩ := replace_end R t.line t.ends fresh hz tail inside free
  exact ⟨⟨_,_,T,q,ends,small.trans sub,t.fixed,Ne.symm eq⟩,small,lt⟩

#print axioms ends_of
#print axioms initial
#print axioms replace_end
#print axioms Track.improve

end Reroute
end GNRS.Augment
