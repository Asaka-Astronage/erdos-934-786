#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

struct Clause {
    std::vector<int> literals;
    bool live = true;
};

// This checker accepts the ordered RUP fragment of LRAT. RAT lines are rejected.
class Checker {
public:
    void read_cnf(const char* path) {
        std::ifstream input(path);
        require(static_cast<bool>(input), "cannot open CNF");
        std::string type;
        std::string word;
        while (input >> word && word == "c") std::getline(input, word);
        std::size_t count = 0;
        require(word == "p" && (input >> type >> variables >> count) &&
                    type == "cnf" && variables >= 0,
                "invalid DIMACS header");
        clauses.reserve(count + 1);
        values.resize(static_cast<std::size_t>(variables) + 1);
        epochs.resize(values.size());
        for (std::size_t i = 0; i < count; ++i) {
            std::vector<int> clause;
            int literal;
            while (input >> literal && literal != 0) {
                check_literal(literal);
                clause.push_back(literal);
            }
            require(input && literal == 0, "truncated DIMACS clause");
            clauses.push_back({std::move(clause)});
        }
        require(!(input >> word), "unexpected data after DIMACS clauses");
        last_added = count;
    }

    void read_proof(const char* path) {
        std::ifstream input(path);
        require(static_cast<bool>(input), "cannot open proof");
        std::string line;
        while (std::getline(input, line)) {
            ++line_number;
            std::istringstream words(line);
            std::string first;
            if (!(words >> first) || first == "c") continue;

            const auto index = read_number(first);
            std::string next;
            require(index > 0 && (words >> next), "invalid LRAT line");
            if (next == "d") {
                delete_clauses(words);
                continue;
            }

            require(static_cast<std::size_t>(index) > last_added, "non-increasing clause ID");
            std::vector<int> addition;
            auto literal = read_number(next);
            while (literal != 0) {
                check_literal(literal);
                addition.push_back(static_cast<int>(literal));
                require(static_cast<bool>(words >> literal), "unterminated addition");
            }

            ++epoch;
            bool conflict = false;
            for (int lit : addition) {
                if (!assume(-lit)) conflict = true;
            }
            long long hint;
            while (words >> hint && hint != 0) {
                require(hint > 0, "RAT hints are unsupported");
                require(!conflict, "hint supplied after conflict");
                const auto& clause = live_clause(hint);
                int unit = 0;
                for (int lit : clause.literals) {
                    require(value(lit) != 1, "hint clause is satisfied");
                    if (value(lit) == 0 && lit != unit) {
                        require(unit == 0, "hint clause is neither unit nor conflicting");
                        unit = lit;
                    }
                }
                if (unit == 0) {
                    conflict = true;
                } else {
                    require(assume(unit), "unit assignment is inconsistent");
                }
            }
            require(words && hint == 0 && !(words >> next), "invalid hint list");
            require(conflict, "missing RUP conflict");

            const auto id = static_cast<std::size_t>(index);
            if (id >= clauses.size()) clauses.resize(id + 1, Clause{{}, false});
            last_added = id;
            if (addition.empty()) proved = true;
            clauses[id] = {std::move(addition)};
        }
        require(proved, "no verified empty clause");
    }

    std::size_t line_number = 0;

private:
    int variables = 0;
    std::size_t last_added = 0;
    std::vector<Clause> clauses = {Clause{{}, false}};
    std::vector<std::int8_t> values;
    std::vector<std::uint64_t> epochs;
    std::uint64_t epoch = 0;
    bool proved = false;

    static long long read_number(const std::string& word) {
        std::size_t characters;
        const auto number = std::stoll(word, &characters);
        require(characters == word.size(), "invalid integer");
        return number;
    }

    void check_literal(long long literal) const {
        require(literal >= -variables && literal <= variables, "literal out of range");
    }

    Clause& live_clause(long long index) {
        require(index > 0 && static_cast<std::size_t>(index) < clauses.size() &&
                    clauses[index].live,
                "hint or deletion names an absent clause");
        return clauses[index];
    }

    void delete_clauses(std::istringstream& words) {
        long long index;
        while (words >> index && index != 0) {
            auto& clause = live_clause(index);
            clause.live = false;
            std::vector<int>().swap(clause.literals);
        }
        std::string tail;
        require(words && index == 0 && !(words >> tail), "invalid deletion list");
    }

    int value(int lit) const {
        const int index = lit > 0 ? lit : -lit;
        if (epochs[index] != epoch) return 0;
        return lit > 0 ? values[index] : -values[index];
    }

    bool assume(int lit) {
        const int index = lit > 0 ? lit : -lit;
        if (value(lit) == -1) return false;
        values[index] = lit > 0 ? 1 : -1;
        epochs[index] = epoch;
        return true;
    }
};

}  // namespace

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: check_lrat INSTANCE.cnf PROOF.lrat\n";
        return 2;
    }
    Checker checker;
    try {
        checker.read_cnf(argv[1]);
        checker.read_proof(argv[2]);
        std::cout << "VERIFIED " << argv[1] << "\n";
    } catch (const std::exception& error) {
        std::cerr << "proof line " << checker.line_number << ": " << error.what() << "\n";
        return 1;
    }
}
