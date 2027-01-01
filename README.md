# dafny-quicksort

Quicksort implemented with [Dafny](https://dafny.org/), a verification-aware programming language.

> **Key optimizations:**
> - **Median-of-three** to pick an optimal pivot
> - **Dutch National Flag partition** to avoid $O(N^2)$ time for cases with lots of duplicates

## Why?

After taking CSE 331 (Software Design and Implementation) and CSE 332 (Data Structures and Algorithms) at UW, I got interested in formal verification in CSE 331 and wanted to try applying it to Quicksort from CSE 332. I also incorporated the Dutch National Flag partition from CSE 331 and median-of-three pivot selection from CSE 332.
