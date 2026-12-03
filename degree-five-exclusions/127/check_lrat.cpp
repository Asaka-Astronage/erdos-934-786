// Check the positive-hint (ordered RUP) subset of text LRAT used here.
// Input DIMACS uses one clause per line. No deleted clause is available as a hint.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Clause = std::vector<int>;
static void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}
static std::vector<Clause> clauses(1);
static std::vector<char> live(1, false);
static std::vector<int> stamp;
static std::vector<int8_t> value;
static int vars;
static Clause read_clause(std::istream& in) {
    Clause cl;
    int l;
    while (in >> l && l) {
        require(l >= -vars && l <= vars, "literal out of bounds");
        cl.push_back(l);
    }
    require(bool(in) && l == 0, "clause missing zero");
    return cl;
}
static void endline(std::istream& in) {
    std::string extra;
    require(!(in >> extra), "unexpected trailing input");
}
int main(int argc, char** argv) {
    try {
        require(argc == 3, "usage: check_lrat cnf proof");
        std::ifstream cnf(argv[1]), proof(argv[2]);
        require(cnf.good() && proof.good(), "input open");
        std::string p,fmt,line;
        int count;
        require(bool(cnf >> p >> fmt >> vars >> count) && p=="p" && fmt=="cnf" && vars>=1 && count>=0, "DIMACS header");
        for (int i=0;i<count;++i) {
            clauses.push_back(read_clause(cnf));
            live.push_back(true);
        }
        endline(cnf);
        stamp.assign(vars+1,0);
        value.assign(vars+1,0);
        int last=count;
        bool empty=false;
        while (std::getline(proof,line)) {
            std::istringstream in(line);
            int id;
            require(bool(in >> id), "missing proof id");
            in >> std::ws;
            if (in.peek()=='d') {
                in.get();
                require(id==last, "bad deletion label");
                int j;
                while(in >> j && j) {
                    require(j>0 && j<=last && live[j], "bad deletion");
                    live[j]=false;
                    Clause().swap(clauses[j]);
                }
                require(bool(in) && j==0, "missing deletion zero");
                endline(in);
                continue;
            }
            require(id>last, "nonincreasing proof id");
            Clause cl=read_clause(in);
            auto set_lit=[&](int l) {
                int v=std::abs(l);
                if (stamp[v]==id) return value[v]==(l>0?1:-1);
                stamp[v]=id;
                value[v]=l>0?1:-1;
                return true;
            };
            bool conflict=false;
            for(int l:cl) if (!set_lit(-l)) conflict=true;
            int j;
            while(in >> j && j) {
                require(!conflict && j>0 && j<=last && live[j], "invalid hint");
                int unit=0;
                for(int l:clauses[j]) {
                    int v=std::abs(l);
                    if (stamp[v]!=id) {
                        require(unit==0 || unit==l, "hint not unit");
                        unit=l;
                    } else {
                        require(value[v]!=(l>0?1:-1), "satisfied hint");
                    }
                }
                if (unit) require(set_lit(unit), "inconsistent unit");
                else conflict=true;
            }
            require(bool(in) && j==0 && conflict, "no RUP conflict");
            endline(in);
            if(cl.empty()) empty=true;
            clauses.resize(id+1);
            live.resize(id+1,false);
            clauses[id]=std::move(cl);
            live[id]=true;
            last=id;
        }
        require(empty,"missing proved empty clause");
        std::cout << "VERIFIED\n";
        return 0;
    } catch(const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
