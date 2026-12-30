# 逆序数与独立性

[English](README.md) · [九点构造详解](docs/overview.zh-CN.md) · [四点稳定性](Signed-four/README.md) · [发布记录](https://github.com/Kevin-xlx/four-point-causal-counts/releases)

把两个坐标看成一个人在两场考试中的百分位。独立抽取若干人，按第一场成绩排序，再数有多少对人在第二场的先后次序相反。假如知道这个数字每个取值的精确概率，能判断两场成绩是否独立吗？

**一般情况下，知道二至九点的全部计数分布仍然不够。** [九点构造](docs/nine-point.md)给出同一个光滑、处处为正、边缘均匀的非独立密度。对每个样本量分别观察，它的逆序数分布都与独立情形完全一致。在二维因果菱形中，可比对数等于总对数减去逆序数。[最初的四点证明](docs/four-point.md#the-original-four-point-example)解释了几何联系。

**加上交换对称性和固定的协方差符号，四点就够了。** 要求交换两个坐标后联合分布不变，并且对所有有界可测实函数 $f$，$\operatorname{Cov}(f(X),f(Y))$ 同时非负或同时非正。这里不要求联合分布有密度。

## 已通过 Lean 验证的结果

令 $E=\int_{[0,1]^2}(C(x,y)-xy)^2\,dx\,dy$。四点逆序数有七种取值，记其概率向量与独立时的 $(1,3,5,6,5,3,1)/24$ 之间的总变差距离为 $\delta$，即各项绝对差之和的一半。

| 版本 | 交换对称条件下的结论 | 说明与源码 |
| --- | --- | --- |
| [signed9-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/signed9-v1) | 两种固定符号均有 $9E\le\delta$ | [定理说明](Signed-four/README.md) · [真实秩定理](Signed-four/SignedTerminal.lean) · [45 模块完整包](Signed-four/SignedFour-Lean-verified.zip) |
| [psd16-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/psd16-v1) | 非负分支有更强的 $16E\le\delta$ | [证明](docs/four-point-psd.md) · [Lean](PSD-copula-four/README.md) |
| [sharp18-v1](https://github.com/Kevin-xlx/four-point-causal-counts/releases/tag/sharp18-v1) | 非负分支的三点单调概率至少为 $1/3+18E$ | [证明与等号例子](docs/three-point.md) · [Lean](PSD-copula-sharp18/README.md) |

负半定指中心化协方差。早期四点版本只验证了负分支的标量步骤，现已在 signed9-v1 中完成真实四次独立抽样的证明。三点定理的例子构造另见正文。四点常数是否最优尚未确定。

## 阅读路线

| 主题 | 研究笔记 | 复核 |
| --- | --- | --- |
| 反例 | [四点](docs/four-point.md#the-original-four-point-example) · [五点](docs/five-point.md) · [八点](docs/simultaneous.md) · [九点](docs/nine-point.md) | [有理数证书](scripts/verify_nine.py) · [系数](scripts/audit_coefficients.py) · [四阶项](scripts/audit_quartic.py) |
| 计数约束 | [维数与重建](docs/dimension.md) · [固定排列条目](docs/pins.md) | [维数](scripts/verify_dimension.py) · [固定条目](scripts/verify_pins.py) · [矩阵](scripts/verify_pin_matrix.py) |
| 增加观测信息 | [多记录一位](docs/sharp.md) · [九点推广](docs/sharp-nine.md) | [模式恒等式](scripts/verify_sharp.py) |
| 偏差估计 | [完整排名分布](docs/tv.md) · [矩形偏差](docs/leveque.md) | 解析证明 |

## 如何复现

在仓库根目录使用 Python 3.9 或更新版本，仅需标准库。请保留断言检查。

~~~sh
python3 -B scripts/verify_nine.py
python3 -B scripts/audit_coefficients.py
python3 -B scripts/audit_quartic.py
~~~

[完整脚本清单](scripts/README.md)说明各项有限计算的作用。九点存在性证明还依赖正文中的解析论证，尚未形式化。复核四点符号定理时，请解压完整包，按包内 README 使用 Lean 4.19.0 与指定版本的 Mathlib。三个 Lean 目录及原始压缩包均保留发布时的路径。

[目录与旧路径对照](docs/README.md) · [原中文长文](docs/overview.zh-CN.md) · [完整四点解析证明](docs/four-point.md)

这些研究稿由 AI 辅助完成，未经同行评议，优先权未确定。是否存在同一个非均匀分布，使所有样本量的逆序数分布都与独立情形一致，仍是这里的开放问题。
