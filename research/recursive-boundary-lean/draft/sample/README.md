# 补充论证

* [CheckCore.lean](CheckCore.lean) 和 [Check.lean](Check.lean) 对本分支的定理做类型与传递公理检查。目前只由主端安排核验。`CheckCore` 的声明已收入 [统一审计入口](../../output/lean/audit/Kernel.lean)，`Check` 依赖尚未核验的 `ClosedData`。
* [Quotient.lean](Quotient.lean) 拟证归一化后商去中心对，投影叶向量仍有正的有序最大子式。沿两个单位行逐次作 Laplace 展开。
* [Gale.lean](Gale.lean) 拟证任意正 $(n+2)\times n$ 实矩阵的行依赖都可写成 $(-1)^j\alpha_j(b-s_j a)$，其中 $\alpha_j>0$ 且 $s_j$ 严格递增。向量 $u$、$v$ 分别由去掉末行、首行后的余子式取正值得到。其二阶子式等于一个公共正因子乘以相应的有序补子式。取 $\alpha=u+v$、$s=v/(u+v)$，再利用首尾两坐标唯一确定依赖。该式对应 [自足稿](../../input/four-wall.tex) 的交错核坐标。开集反例不依赖这一一般化。

2026-12-12 03:51 UTC 移交时，两个一般化草稿均未核验，仅供接续参考。
