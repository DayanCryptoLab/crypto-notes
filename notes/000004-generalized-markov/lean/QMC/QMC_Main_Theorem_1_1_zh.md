# 主定理 1.1　广义马尔可夫树上的星型 \(L_2\) 偏差

本文对应英文稿（`note.pdf`）第 4 页的 Main Theorem 1.1 和第 26 页的 Theorem 6.3。以下用带有明确量词的不等式表达原文的渐近记号。所有对数均为自然对数。

## 定义

固定整数 \(k\ge3\)。考虑满足下式的正整数三元组 \((x,y,N)\)。
\[
 1\le x\le y<N,\qquad x^2+y^2+N^2+k=kxyN+3 .
\]
这个写法与原文的 \(x^2+y^2+N^2=kxyN-k+3\) 等价。它保证在 Lean 的自然数类型中无须处理截断减法。此时 \(N\ge2\)。

**路径与有符号计数。** 用 \((a,b,z;U,W,H)\) 表示三个坐标及分别附着在它们上面的三个有符号计数。根状态为 \((1,1,1;0,0,0)\)。每一步只允许以下两种变换，右端的计数均用变换前的值计算。
\[
\begin{aligned}
 L(a,b,z;U,W,H)&=(b,z,kbz-a;-W,-H,1-U),\\
 R(a,b,z;U,W,H)&=(a,z,kaz-b;-U,-H,1-W).
\end{aligned}
\]
到达 \((x,y,N)\) 的路径是从根出发、最终坐标为 \((x,y,N)\) 的任意有限步序列。对所选路径，令 \(H\) 表示终点第三个坐标 \(N\) 所带的有符号计数。估计对每条这样的路径分别成立，无须假设路径唯一。

**点集与反射。** 对 \(N\ge2\) 和整数 \(h\)，定义
\[
 P_{N,h}=\left(\left(\frac iN,\frac{hi\bmod N}{N}\right)\right)_{i=0}^{N-1},
\]
其中余数取在 \(\{0,\ldots,N-1\}\) 中。对于 \(0<g<N\)，令
\[
 P^\pm_{N,g}=P_{N,g}\uplus P_{N,N-g}.
\]
由于 \(N-g\equiv-g\pmod N\)，第二部分等于 \(P_{N,-g}\)。符号 \(\uplus\) 表示按重数合并。即使两个点重合，仍保留两个条目，因此反射规则共有 \(2N\) 个条目。

**偏差与误差。** 对 \([0,1)^2\) 中含 \(m\ge1\) 个条目的点多重集 \(P=((X_i,Y_i))_{i=0}^{m-1}\)，在 \((u,v)\in[0,1]^2\) 上定义
\[
 \Delta_P(u,v)=\sum_{i=0}^{m-1}
  \mathbf 1_{\{X_i<u,\ Y_i<v\}}-muv,\qquad
 D(P)=\left(\int_0^1\!\int_0^1\Delta_P(u,v)^2\,dv\,du\right)^{1/2}.
\]
这里取非负平方根。\(D(P)\) 是未归一化的星型 \(L_2\) 偏差。右上角 \((u,v)\) 在单位正方形上均匀分布时，以落入 \([0,u)\times[0,v)\) 的条目所占的比例估计面积，其均方根误差为 \(D(P)/m\)。对所选的 \(N,g\)，记 \(D=D(P_{N,g})\)，\(D_\pm=D(P^\pm_{N,g})\)。

## 命题

对每个固定的整数 \(k\ge3\)，下列两部分同时成立。

### 一、所有解和所有路径上的一致估计

存在五个只依赖于 \(k\) 的正实常数 \(R_k,c_k,C_k,d_k,B_k\)，使得对每一个上述整数解 \((x,y,N)\)，均有以下结论。

1. 从根到 \((x,y,N)\) 至少存在一条路径。
2. 恰有一个整数 \(g\) 满足 \(0<g<N\) 且 \(yg\equiv x\pmod N\)。这个 \(g\) 与 \(N\) 互素。
3. 使用这个 \(g\)，对到达该解的每条路径及其终点计数 \(H\)，令 \(S=(k-3)^2H^2\)。以下三个不等式同时成立。
\[
 \left|D^2-\frac{S}{36}\right|\le R_k(1+\log N),
\]
\[
 c_k(\log N+S)\le D^2\le C_k(\log N+S),
\]
\[
 d_k\log N\le D_\pm^2\le B_k\log N.
\]
这五个常数可在选取解、生成元和路径之前统一选定。此处无须假设 \(N\) 充分大。

### 二、任意趋于无穷的解序列上的最优阶判据

保持 \(k\) 固定，任取满足上述条件的解序列 \((x_j,y_j,N_j)_{j\in\mathbb N}\)，满足 \(N_j\to+\infty\)。为每一项任选一条到达该解的路径，记其终点计数为 \(H_j\)。令 \(g_j\) 为第一部分确定的唯一生成元。各条路径无须互为前缀，也无须属于同一分支。令
\[
 e_j=\frac{D(P_{N_j,g_j})}{N_j},\qquad
 e^\pm_j=\frac{D(P^\pm_{N_j,g_j})}{2N_j},\qquad
 r_j=\frac{\sqrt{\log N_j}}{N_j}.
\]

称误差序列 \(f_j\) 具有最优阶，如果存在正实常数 \(\alpha,\beta\) 和自然数 \(j_0\)，使对每个 \(j\ge j_0\) 都有 \(\alpha r_j\le f_j\le\beta r_j\)。以下结论同时成立。

1. 若 \(k=3\)，普通规则的误差 \(e_j\) 对所有这样的序列均具有最优阶。
2. 若 \(k\ge4\)，普通规则的误差 \(e_j\) 具有最优阶，当且仅当存在正实常数 \(K\) 和自然数 \(j_1\)，使得
\[
 \forall j\ge j_1,\qquad |H_j|\le K\sqrt{\log N_j}.
\]
3. 对每个 \(k\ge3\)，反射规则的误差 \(e^\pm_j\) 对所有这样的序列均具有最优阶。

这里 \(\alpha,\beta,j_0,K,j_1\) 均在序列和路径选定后量化，可以依赖于这些选择以及固定的 \(k\)，但不能随 \(j\) 改变。普通规则与反射规则的最优阶定义分别量化各自的常数。

## Lean 4 对照

合并定理为 `QMC.MainTheorem.main_theorem_1_1`，文件为 `MainTheorem.lean`。

| 数学对象 | 对应的 Lean 名称 |
|---|---|
| 方程、路径和所选路径序列 | `QMC.Markov.Equation`、`QMC.Markov.Path`、`QMC.Markov.Family` |
| 生成元条件 | `QMC.MainTheorem.Generator` |
| 普通与反射的偏差平方 \(D^2,D_\pm^2\) | `QMC.Star.raw`、`QMC.Star.sym` |
| 第一部分 | `QMC.MainTheorem.AtEverySolution` |
| 两个归一化均方根误差 | `QMC.MainTheorem.ordinaryError`、`QMC.MainTheorem.reflectedError` |
| 最优阶的双边定义 | `QMC.MainTheorem.OptimalOrder` |
| 路径计数的最终上界 | `QMC.MainTheorem.ScoreBound` |

在代码中，\(k,x,y,N,g\) 和路径长度使用自然数，有符号计数 \(U,W,H\) 使用整数。计算实数不等式时先转换到实数类型。合并证明使用修订版项目中已证明的结果及 Lean 数学库。原有的 `QMC.Introduction` 模块是此文件的依赖。
