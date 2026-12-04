// Guide CaDiCaL using temporary assumptions, then solve the unchanged CNF
// with no assumptions. Only that final result may certify the full formula.
// Build with CaDiCaL's public header and static library, for example:
// g++ -O3 -std=c++11 -I cadical/src Order67AllLeafGuided.cpp \
//     cadical/build/libcadical.a -o all-leaf-guided

#include "cadical.hpp"
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

class Deadline : public CaDiCaL::Terminator {
  std::chrono::steady_clock::time_point end;
public:
  explicit Deadline(int seconds)
      : end(std::chrono::steady_clock::now() + std::chrono::seconds(seconds)) {}
  bool terminate() override { return std::chrono::steady_clock::now() >= end; }
};

int main(int argc, char **argv) {
  if (argc != 6) {
    std::cerr << "usage: all-leaf-guided CNF LRAT ASSUMPTIONS SECONDS CONFLICTS_PER_ASSUMPTION\n";
    return 1;
  }
  const int seconds = std::atoi(argv[4]);
  const int conflicts = std::atoi(argv[5]);
  if (seconds <= 0 || conflicts <= 0) return 1;
  std::ifstream input(argv[3]);
  if (!input) return 1;
  std::vector<int> choices;
  int literal;
  while (input >> literal) {
    if (!literal) return 1;
    choices.push_back(literal);
  }
  if (!input.eof()) return 1;

  CaDiCaL::Solver solver;
  solver.set("lrat", 1);
  solver.set("binary", 1);
  solver.set("quiet", 1);
  if (!solver.trace_proof(argv[2])) return 1;
  int variables;
  const char *error = solver.read_dimacs(argv[1], variables);
  if (error) {
    std::cerr << error << '\n';
    return 1;
  }
  for (int choice : choices) {
    if (std::abs(choice) > variables) return 1;
    solver.freeze(choice);
  }
  Deadline deadline(seconds);
  solver.connect_terminator(&deadline);
  std::cout << "CaDiCaL " << CaDiCaL::Solver::version()
            << "; " << choices.size() << " temporary assumption queries\n" << std::flush;
  for (int choice : choices) {
    if (deadline.terminate()) break;
    solver.limit("conflicts", conflicts);
    solver.assume(choice);
    int result = solver.solve();
    std::cout << "assumption " << choice << ": " << result << '\n' << std::flush;
    solver.flush_proof_trace();
    if (result == 10) {
      std::cout << "SAT under an assumption; the full CNF is satisfiable\n";
      solver.close_proof_trace();
      return 10;
    }
  }
  solver.reset_assumptions();
  solver.limit("conflicts", -1);
  if (deadline.terminate()) {
    solver.close_proof_trace();
    std::cout << "Time budget exhausted; no unconditional UNSAT result\n" << std::flush;
    return 0;
  }
  std::cout << "Final solve with no assumptions\n" << std::flush;
  int result = solver.solve();
  solver.close_proof_trace();
  std::cout << "unconditional result: " << result << '\n' << std::flush;
  return result;
}
