/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Written on the Wall II - Conjecture 310

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

The proof and its formalization were developed with OpenAI Codex.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture310

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An upper bound for total domination in terms of the distance sum at any vertex. -/
@[category API, AMS 5]
private theorem totalDominationNumber_le_ceil_of_distSum
    (G : SimpleGraph V) [Nontrivial V] (hG : G.Connected) (v : V) :
    G.totalDominationNumber ≤ ⌈1 + ((∑ x : V, G.dist v x : ℕ) : ℝ) / 3⌉₊ := by
  classical
  let A := Finset.univ.filter (fun x => G.Adj v x)
  let B := Finset.univ.filter (fun x => G.dist v x = 2)
  let C := Finset.univ.filter (fun x => 3 ≤ G.dist v x)
  let σ := ∑ x : V, G.dist v x
  change G.totalDominationNumber ≤ ⌈1 + (σ : ℝ) / 3⌉₊
  choose neighbor hadj using hG.preconnected.exists_adj_of_nontrivial
  have hA : A.Nonempty :=
    ⟨neighbor v, by simp [A, hadj]⟩
  have common (x : B) : ∃ w ∈ A, G.Adj (x : V) w := by
    have hx := (Finset.mem_filter.mp x.property).2
    have hd : G.edist v x = 2 := by
      simpa [hx] using (hG v x).coe_dist_eq_edist.symm
    obtain ⟨w, hw⟩ := (G.edist_eq_two_iff.mp hd).2.2
    obtain ⟨hvw, hxw⟩ := G.mem_commonNeighbors.mp hw
    exact ⟨w, by simp [A, hvw], hxw⟩
  have weighted : A.card + 2 * B.card + 3 * C.card ≤ σ := calc
    _ = (∑ x ∈ A, (1 : ℕ)) + (∑ x ∈ B, (2 : ℕ)) + (∑ x ∈ C, (3 : ℕ)) := by
      simp [Nat.mul_comm]
    _ = ∑ x : V, ((if G.Adj v x then 1 else 0) + (if G.dist v x = 2 then 2 else 0) +
                  (if 3 ≤ G.dist v x then 3 else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, A, B, C]
    _ ≤ σ := Finset.sum_le_sum fun x _ => by
      by_cases ha : G.Adj v x
      · simp [ha, G.dist_eq_one_iff_adj.mpr ha]
      · simp only [ha, if_false, zero_add]
        split_ifs <;> omega
  -- Include the root, neighbors that cover the second layer, and a neighbor of
  -- each vertex at distance at least three.
  have bound (D : Finset V) (hDA : D ⊆ A) (hD : D.Nonempty)
      (hDB : ∀ x ∈ B, ∃ y ∈ D, G.Adj x y) :
      G.totalDominationNumber ≤ 1 + D.card + C.card := by
    let S := insert v (D ∪ C.image neighbor)
    have hdom : G.IsTotalDominating (↑S : Set V) := by
      intro x
      by_cases h0 : x = v
      · subst x
        obtain ⟨y, hy⟩ := hD
        exact ⟨y, by simp [S, hy], (Finset.mem_filter.mp (hDA hy)).2⟩
      by_cases h1 : G.Adj v x
      · exact ⟨v, by simp [S], h1.symm⟩
      have hd := hG.one_lt_dist_of_ne_of_not_adj (Ne.symm h0) h1
      by_cases h2 : G.dist v x = 2
      · obtain ⟨y, hy, hxy⟩ := hDB x (by simp [B, h2])
        exact ⟨y, by simp [S, hy], hxy⟩
      · have hx : x ∈ C := by simp [C]; omega
        have hy : neighbor x ∈ C.image neighbor := Finset.mem_image_of_mem neighbor hx
        exact ⟨neighbor x, Finset.mem_insert_of_mem (Finset.mem_union_right D hy), hadj x⟩
    calc
      G.totalDominationNumber ≤ S.card := Nat.sInf_le ⟨S, ⟨hdom, rfl⟩⟩
      _ ≤ (D ∪ C.image neighbor).card + 1 := Finset.card_insert_le _ _
      _ ≤ D.card + (C.image neighbor).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ 1 + D.card + C.card := by
        have := Finset.card_image_le (s := C) (f := neighbor)
        omega
  by_cases hB : B.Nonempty
  · have usingA := bound A (fun _ hx => hx) hA (fun x hx => common ⟨x, hx⟩)
    choose pick hpA hpAdj using common
    let D := B.attach.image pick
    have hDA : D ⊆ A := by
      intro w hw
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw
      exact hpA x
    have hD : D.Nonempty := hB.attach.image pick
    have usingB := bound D hDA hD (fun x hx =>
      ⟨pick ⟨x, hx⟩, Finset.mem_image_of_mem pick (B.mem_attach ⟨x, hx⟩), hpAdj ⟨x, hx⟩⟩)
    have hcard : D.card ≤ B.card := Finset.card_attach (s := B) ▸ Finset.card_image_le
    have hγ : 3 * G.totalDominationNumber ≤ 3 + σ := by omega
    have hreal : 3 * (G.totalDominationNumber : ℝ) ≤ 3 + (σ : ℝ) := by exact_mod_cast hγ
    have hraw : (G.totalDominationNumber : ℝ) ≤ 1 + (σ : ℝ) / 3 := by linarith
    exact_mod_cast hraw.trans (Nat.le_ceil _)
  · have hγ := bound {neighbor v} (by simp [A, hadj]) (by simp)
      (fun x hx => (hB ⟨x, hx⟩).elim)
    have hpos := Finset.card_pos.mpr hA
    have hσ : 3 * C.card < σ := by omega
    have hreal : 3 * (C.card : ℝ) < (σ : ℝ) := by exact_mod_cast hσ
    have hceil : (1 + C.card : ℕ) < ⌈1 + (σ : ℝ) / 3⌉₊ := by
      apply Nat.lt_ceil.mpr
      push_cast
      linarith
    simp only [Finset.card_singleton] at hγ
    omega

/--
For a finite connected graph on more than two vertices, the total domination
number is at most the ceiling of one plus one third of the smallest total distance
from a vertex to all vertices.
-/
@[category research solved, AMS 5]
theorem conjecture310 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ ⌈1 + (G.minTotalDistance : ℝ) / 3⌉₊ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hmin : G.minTotalDistance ∈ Set.range (fun v : V => ∑ x : V, G.dist v x) :=
    Nat.sInf_mem (Set.range_nonempty _)
  obtain ⟨v, hv⟩ := hmin
  rw [← hv]
  exact totalDominationNumber_le_ceil_of_distSum G hG v

end WrittenOnTheWallII.GraphConjecture310
