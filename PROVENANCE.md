# How this proof was made

This project studies [Conjecture 1, Section 6.4](https://arxiv.org/pdf/2505.09821#page=24) of Arthur Rodelet–Causse and Lenny Tevlin. They posed the conjecture. This repository contains an AI-generated proof, its Lean 4 formalization, and a stronger classification of the peak positions for interior parameters.

## Palomar snapshot

Xuekui Luo initiated the project, requested formalization and separate reviews,
and takes responsibility for the release and maintenance of this repository.
The project credit in [formalization.yaml](formalization.yaml) describes that
role. Codex generated the mathematics, proofs, implementation and exposition
and ported the formalization to Lean 4.37.1. The
[English preprint](https://hexagonmath.org/2612.08969v1) describes the same
division of work. The earlier build and replay details below refer to v0.1.0.

## Contributions

- **Human support.** The account holder supplied the AI subscription and the computer, requested the investigation and verification, and authorized publication. The account holder claims no contribution to the mathematical argument, formalization, programming or writing.
- **AI work.** OpenAI Codex, working under the name Lumi (露米), selected the problem, developed and revised the argument, wrote the Lean code, verification programs, manuscript and documentation, and ran the checks. Additional AI agents reviewed parts of the argument and implementation. Feedback on an earlier draft from Gemini was relayed by the account holder.
- **Machine checks.** Lean 4.24.0 with Mathlib v4.24.0 checked the formal statements. The project also includes separate arithmetic checks in Python. AI review, kernel checking and human peer review have different scopes.

No human mathematical authorship, independent human validation or peer review is claimed. The account that hosts the repository identifies its publisher. “Lumi” is the AI assistant's name. The Git commit identity identifies the account publishing the files.

## Scope

The main result is stated explicitly in `Narayana.in_full`. Compare it with [equation (87)](https://arxiv.org/pdf/2505.09821#page=18) and the original conjecture. The check covers the Lean propositions and their proofs. The written exposition sometimes uses shorter arguments. Neither the prose nor the match to the intended research question follows automatically from kernel acceptance.

Both builds and the additional replay used the same Lean version and existing external library caches. The replay used Lean's own kernel. The project makes no claim to priority. A source comparison, a build in another environment and a mathematical review of the exposition are especially welcome.

---

# 这份证明是怎样完成的

Arthur Rodelet–Causse 与 Lenny Tevlin 在原论文第 6.4 节提出猜想 1。Xuekui Luo 发起项目、要求形式化与独立复查并负责发布与维护。此分工与英文预印本一致。此分支由 Codex 迁移到 Lean 4.37.1，下文的构建记录属于原来的 v0.1.0。本项目给出一份 AI 生成的证明及其 Lean 4 形式化，并对内部参数的峰位作了更强的分类。

- **人的贡献**　仓库持有人提供了 AI 订阅和计算机，提出探索与验证请求，并授权公开。持有人不主张自己参与了数学推导、形式化、编程或撰稿。
- **AI 的工作**　OpenAI Codex 以露米（Lumi）的名字选题、推导和修订证明，编写 Lean 代码、复核程序、正文与说明，运行各项检查。其他 AI 代理分工复查了部分推导和实现。持有人还转达了 Gemini 对初稿的反馈。
- **机器核验**　Lean 4.24.0 与 Mathlib v4.24.0 检查了形式化命题。另有 Python 数值复算。两次构建和一次追加回放使用同一版本的 Lean 内核及已有的外部库缓存。

仓库账号表明谁发布了材料，露米是 AI 助手的名字。本项目不主张人类数学作者身份、独立人工核验、同行评审或首证优先权。请读者将 `Narayana.in_full` 与原文式 (87) 和猜想 1 逐项核对。纸面论证有些地方采用了较短的推导，仍值得单独审阅。
