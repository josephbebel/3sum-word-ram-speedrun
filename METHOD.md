# From a mask histogram to the 3SUM exponent

The [parent proof](https://github.com/LamKappa/3sum-word-ram-speedrun/tree/58aadcbcb28a2ff72d33ae28bf82279ec9942396) uses the construction from [*Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank*, v2](https://github.com/LamKappa/research-results/tree/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram), an AI-generated release maintained by Chang Xu (LamKappa). That work combines [Tao He’s signed subgroup and mask method](https://github.com/HtBest/3sum-bound/tree/1fb7e2da07506d887db997e453af2853ae2c047e) with a rectangular rank bound. This note describes how changing the mask family and the allocation of work affects the exponent.

The key constraint is that the *same* layout must work for two opposite moments. A large displacement increases one and decreases the other. The negative moment determines how many shifts can be used. The positive moment controls the cost of correcting for displaced entries. The group of shifts also controls a dimension of the rectangular product.

## 1. The histogram

A mask is a subset of $\mathbb Z/11\mathbb Z$. Read an integer seed from its low bit upwards, with bit zero denoting position zero. For each seed, take the images under $x\mapsto ax+b$ for $a\ne0$. Within each of these seven families, group by translation and choose the least integer in each translation orbit. If there are $r_i$ representatives in family $i$, the family contains $11r_i$ masks. For example, the first seed gives all unordered pairs, in five translation orbits.

| Seed | Set size | $r_i$ | Multiplicity $m_i$ of each mask | Negative weight | Positive weight |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 5 | 57503841650290 | 10000000000000000 | 10000000 |
| 11 | 3 | 10 | 70001446817859 | 15247556192739240 | 6223077 |
| 39 | 4 | 10 | 151699149772243 | 23418552756593222 | 3894945 |
| 151 | 5 | 2 | 246812003643378 | 36159946750137095 | 2444333 |
| 111 | 6 | 10 | 5993631296399 | 56451625997040800 | 1554710 |
| 559 | 6 | 5 | 5993631296399 | 56451625997040800 | 1554710 |
| 183 | 6 | 2 | 68001605894081 | 56241264862530447 | 1552562 |

There are 44 representatives and 484 masks. Write $W=11\sum_i r_i m_i=35464625489407103$. With $s_i$ the set size, the number of active coordinates is $H=11\sum_i r_i m_i s_i=138232753293437572$. The proof scales the multiplicities by a positive integer $k$.

[Seven.lean](Submission/BOne/Seven.lean) retains the upstream namespace `BOne.Seven` for compatibility. It lists the representatives explicitly. The affine description explains the search. The proof checks the explicit table and requires no classification theorem about affine orbits.

## 2. Four conditional moments

For $\nu\in\{-1,+1\}$ let $w_\nu(S)$ be the weight of the family containing $S$ and let $\mu_B=m_{i(B)}/W$ be the probability of a particular mask $B$. For a nonzero shift there are two cases. With the same tag, the new mask is a uniform rotation of the old mask. With a changed tag, the layout is resampled with the prescribed histogram. The local factors before the histogram correction are

$$
I_\nu(S)=\frac1{11}\sum_{r=0}^{10}2^{\nu |S\setminus(S+r)|},
\qquad
II_\nu(S)=\sum_B\mu_B\,2^{\nu |B\setminus S|}
            \frac{w_\nu(B)}{w_\nu(S)}.
$$

The second sum includes all 484 masks. Rotation invariance removes any fixed rotation of $S$. After conditioning on the histogram, the product of the weight ratios is exactly one. [SevenAverage.lean](Submission/BOne/SevenAverage.lean) charges a factor of $(Wk+1)^{484}$ for this conditioning. [SevenChoice.lean](Submission/BOne/SevenChoice.lean) chooses one layout by bounding the mean of the sum of the two normalized scores. [BlockBounds.lean](Submission/BOne/BlockBounds.lean) includes the zero shift separately. The resulting overhead $2(2+(Wk+1)^{484})$ is at most $2^k$ for sufficiently large $k$ by [Absorb.lean](Submission/BOne/Absorb.lean).

[LocalMoments.lean](Submission/BOne/LocalMoments.lean) checks the local factors by integer arithmetic. Multiplication by 64 clears the negative powers because no mask has more than six elements. The four factors are constant within each of the seven families. For any one case let $F_i$ be the local factor. [MomentBounds.lean](Submission/BOne/MomentBounds.lean) and [SevenRates.lean](Submission/BOne/SevenRates.lean) establish

$$
\prod_i F_i^{r_i m_i}\le 2^d.
$$

| Case | Negative $d$ | Positive $d$ |
|---|---:|---:|
| Same tag | −6614704585756531 | 8391371790568891 |
| Changed tag | −7433386064232954 | 8763790242748777 |

The block repeats the displayed product $11k$ times. The [numerical record](verification/rate.json) gives every rational $F_i$. The [dyadic checker](Submission/BOne/Dyadic.lean) starts a fraction $a/b$ at $(\lfloor 2^{96}a/b\rfloor+1)2^{-96}$. When a product of mantissas $v$ needs a shift $j=\max(0,\lfloor\log_2 v\rfloor-96)>0$, it uses $\lfloor v/2^j\rfloor+1$ and raises the exponent by $j$. It leaves $v$ unchanged at $j=0$. Binary powering uses 60 levels, enough for each $r_i m_i$. The seven factors are multiplied from left to right. Each final mantissa is bounded by $2^{97}$, giving the stated upper exponents.

### How the constants were found

The search grouped masks by affine orbits so that it could adjust seven probabilities and weights. For negative moments, write $w_-(S_i)=2^{s_i}a_i$ and let $p_j$ be the total probability of family $j$. The kernel $K_{ij}$ is the average of $2^{|S_i\cap B|}$ over the masks $B$ in family $j$. This gives

$$
II_-(S_i)=\frac{\sum_j K_{ij}p_j a_j}{2^{s_i}a_i}.
$$

The search used the scaling equations $a_i\sum_j K_{ij}p_j a_j=1$ to choose trial weights. A numerical constrained search followed by higher-precision refinement gave frequencies that nearly balance the two negative-moment restrictions. Rounding the histogram, choosing integer weights and checking all four products gave the inputs above. No claim of optimality or convergence is needed.

## 3. The layout and the three equal costs

Use the binary grid with denominator $U=220000000000000000$. A charge of $a$ at scale $k$ denotes a bound of $2^{ak}$. The following integers determine the layout in [Sizes.lean](Submission/BOne/Sizes.lean).

| Quantity | Value | Interpretation |
|---|---:|---|
| $H$ | 138232753293437572 | Active coordinates |
| $E=U-H$ | 81767246706562428 | Site |
| $t$ | 40883623353281212 | Front part of site |
| $c=E-t$ | 40883623353281216 | Tail part of site |
| $V=U+H+t$ | 399116376646718784 | Word |
| $\sigma=V-11W$ | 9005496263240651 | Tag |
| $q$ | 81767246706562425 | Shift |
| $\beta$ | 40572780769600743 | Truncation share |
| $\alpha=q-\beta$ | 41194465936961682 | Saving |

The two negative-moment requirements, including the rounding losses, are

$$
q+2 \le \sigma + 11\cdot6614704585756531,\qquad
q+1 \le 11\cdot7433386064232954.
$$

They have 65 and 68 units of slack respectively. The larger positive exponent gives the correction charge $\alpha+\sigma+11\cdot8763790242748777$. [SplitSizes.lean](Submission/BOne/SplitSizes.lean) handles base-eleven rounding, using $11<2^4$. The flag length $J=3q$ and the truncation $b=3\beta$ satisfy $bq=J\beta$ and $2(q+1)\le J$. These are fixed integers independent of the input length.

The rectangular format has two equal short dimensions and one long dimension. In the same units their exponents are

$$
X=U+t=260883623353281212,\qquad
Z=V-\alpha+5=357921910709757107.
$$

[Letters.lean](Submission/BOne/Letters.lean) accounts for the extra five units on the long axis. [Format.lean](Submission/BOne/Format.lean) proves $X\le Z$, $Z^2<2X^2$ and the strict bound

$$
\frac{2X^2}{\sqrt{4X^2-Z^2}}<R,\qquad R=358543595877118046.
$$

Equivalently, $4X^4<R^2(4X^2-Z^2)$. The next smaller integer fails that test. The rectangular rank theorem is proved within the [imported development](Submission/BOne/Closed.lean). The strict inequality permits the choice of a finite power and a fixed rank table.

The [probe and expansion estimates](Submission/BOne/TrialBounds.lean) now meet the [batched product bound](Submission/BOne/Tiling.lean) exactly.

| Work | Grid exponent | Value |
|---|---|---:|
| Probes | $V-\beta+5+c$ | 399427219230399262 |
| Expansion | $V-\beta+t+9$ | 399427219230399262 |
| Rectangular product with tail | $R+c$ | 399427219230399262 |

Call this value $T$. The memory charge is $M=U+H$. Taking a rank prefix of length $T-M$ leaves a suffix of length $R-(T-M)$, which fits together with the tail in $M$ units. The suffix also covers the short dimension. [ScoreSize.lean](Submission/BOne/ScoreSize.lean) checks the separate split for the front scoring pass.

For comparison, [the parent’s main charge](https://github.com/LamKappa/3sum-word-ram-speedrun/blob/58aadcbcb28a2ff72d33ae28bf82279ec9942396/Submission/BOne/TrialBounds.lean) was $381317160/210000000=1.815796$ before the terminal allowances. The corresponding $T/U$ here is approximately $1.81557826922908755$.

## 4. From the grid to the benchmark

[Rates.lean](Submission/BOne/Rates.lean) adds eight grid units and then two more for the execution bounds. [UniformCeiling.lean](Submission/BOne/UniformCeiling.lean) uses denominator $U-2$ and time power $T+10$. This keeps the fine estimate available alongside the coarser inequalities in the parent’s interface.

The [single-list reduction](Submission/Port/Rate.lean) uses zero auxiliary weights. Each relevant output is a count of pairs at distinct original positions, excluding the target position. [RateCore.lean](Submission/Port/RateCore.lean) relates a nonzero count to the decision predicate. The [machine simulation](Submission/Port/Bridge.lean) covers setup, execution, scanning and halting on the benchmark word RAM. The program is fixed for a given input magnitude exponent.

One further grid unit covers the outer list reduction. Another absorbs the simulation’s quadratic logarithmic factor. The final exponent in [Submission.lean](Submission.lean) is therefore

$$
\frac{T+12}{U-2}
=\frac{399427219230399274}{219999999999999998}
=\frac{199713609615199637}{109999999999999999}.
$$

This is a bound for integer decision. It gives no real-input or reporting theorem in the benchmark model.
