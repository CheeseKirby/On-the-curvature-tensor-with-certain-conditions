# 平行分布与曲率张量的消失

[原题 · MathOverflow 233094](https://mathoverflow.net/questions/233094) · [Lean 证明](Curvature.lean) · [形式化命题](OMAStatements/S_mo_233094.lean) · [公理检查](Audit.lean)

**结论是 $R\equiv 0$。** 因此流形局部等距于欧氏空间，原题中的 $f_{ij}$ 和 $g_{ij}$ 也全部为零。关键在于题目最后给出的平行性。利用这一点，只需前两条曲率条件，四条混合条件和 $n,m\ge 3$ 的维数限制都可以去掉。

## 哪些条件足够？

将局部正交标架分成两组，记

$$
E=\operatorname{span}\{X_1,\ldots,X_n\},\qquad
F=\operatorname{span}\{Y_1,\ldots,Y_m\}=E^\perp.
$$

假设平行移动保持 $E$，且对任意同组的三个标架向量都有

$$
R(X_i,X_j)X_k=0,\qquad R(Y_i,Y_j)Y_k=0.
$$

由多线性，这两式分别给出 $R(E,E)E=0$ 和 $R(F,F)F=0$。还需处理两组向量混合出现的情形。

## 证明

**第一步，消去前两个位置分属两组的项。** 取 $X\in E$、$Y\in F$，以及任意向量场 $U,V$。由于 $E$ 平行，

$$
R(U,V)X
=\nabla_U\nabla_V X-\nabla_V\nabla_U X-\nabla_{[U,V]}X
\in E.
$$

上式与 $Y$ 正交。交换黎曼曲率张量的两对指标，得到

$$
\langle R(X,Y)U,V\rangle=\langle R(U,V)X,Y\rangle=0.
$$

因为 $U,V$ 任意，所以 $R(X,Y)=0$。由反对称性，$R(Y,X)=0$ 也成立。

**第二步，消去第三个位置单独属于另一组的项。** 取 $X_1,X_2\in E$ 和 $Y\in F$。第一 Bianchi 恒等式给出

$$
R(X_1,X_2)Y=-R(X_2,Y)X_1-R(Y,X_1)X_2=0.
$$

右侧两项都由第一步消失。互换两组在这一步中的角色，同理得到 $R(F,F)E=0$。至此，前三个位置的所有组合都已覆盖，故 $R=0$。

平坦性给出局部结论。若要推出整个流形等距于欧氏空间，还需更多全局信息。例如，平坦环面同样满足题设。

## Lean 形式化

[Curvature.lean](Curvature.lean) 先证明较强的定理，再将它应用于原命题。

| 声明 | 内容 |
| --- | --- |
| `MO233094.flat_of_parallel` | 只用平行性、两组内部的曲率消失、前两指标反对称性、成对交换对称性和第一 Bianchi 恒等式。 |
| `OMA.solution` | 证明 Left to Solve 的完整命题，保留原题的维数条件和四条混合条件。 |

形式化采用局部标架分量模型。`D` 表示沿标架向量的协变微分，`br` 表示沿李括号的协变微分。`InX` 表示向量场的所有 $F$ 分量为零。Lean 检查的是这些假设如何推出全部曲率分量为零。上文从平坦性到局部欧氏性的几何推论未在本项目中形式化。

### 本地复验

安装 [elan](https://github.com/leanprover/elan) 和 Git，在仓库根目录依次运行以下命令。项目固定使用 Lean 和 Mathlib `v4.33.1`。

```sh
lake exe cache get Mathlib.Data.Real.Basic
lake build
lake env lean Audit.lean
```

两条定理的公理检查结果均为 `[propext, Classical.choice, Quot.sound]`。项目源码中没有 `sorry` 或 `admit`。

## 来源与署名

- [Amir Baghban 的 MathOverflow 提问](https://mathoverflow.net/questions/233094)给出了几何问题。
- [@AndrewG179 的工作](https://github.com/lefttosolve2/open-math-agents/pull/171751)给出了 Left to Solve 的形式化命题和原始 Lean 证明。
- [@CheeseKirby 的精简版证明](https://github.com/CheeseKirby/open-math-agents/blob/732731c20c14d8ab6b2a2c488c9dca642198eeea/proofs/mo-233094.lean)先对目标分量应用第一 Bianchi 恒等式，再统一拆分前三个指标。本仓库将这段证明提取为独立定理，并将平台命题写为 `Prop`，便于单独编译。

Lean 源码沿用 [Apache License 2.0](LICENSE)，署名及改动说明见 [NOTICE](NOTICE)。
